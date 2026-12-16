from flask import Flask, request, jsonify
from flask_cors import CORS
from functools import wraps
import os, requests, json, threading, time, logging, re, uuid
# `requests` lazily imports `netrc` the first time it makes a call. The Auto
# Engine, Congress Engine, weekly-email and request threads all make their first
# call at the same moment on boot and have been seen blocked on that import lock
# (SystemExit tracebacks inside get_netrc_auth). Importing it here, before any
# thread exists, takes the lock out of play.
import netrc
import requests.utils
from datetime import datetime, timedelta
from concurrent.futures import ThreadPoolExecutor
import pytz

app = Flask(__name__)
# NOTE: CORS previously allowed "*" alongside the named Netlify origin, which
# defeats the point of naming an origin at all (any site could call this API
# from a browser). Restricted to just your frontend's real origin.
_ORIGINS = ["https://precision-alpha-ai.netlify.app", "https://precisionalphaai.com", "https://www.precisionalphaai.com"]
_ORIGINS += [o.strip() for o in os.environ.get("EXTRA_ORIGINS", "").split(",") if o.strip()]
CORS(app, origins=_ORIGINS)

logging.basicConfig(level=logging.INFO)
logger = logging.getLogger(__name__)

ANTHROPIC_API_KEY = os.environ.get("ANTHROPIC_API_KEY", "")
ALPACA_KEY        = os.environ.get("ALPACA_KEY", "")
ALPACA_SECRET     = os.environ.get("ALPACA_SECRET", "")
ALPACA_BASE_URL   = os.environ.get("ALPACA_BASE_URL", "https://paper-api.alpaca.markets/v2")
ALPACA_DATA_URL   = "https://data.alpaca.markets/v2"
# Options market data (quotes, greeks, implied volatility) lives under a
# different, older API version than stocks — v1beta1, not v2 — on the same
# data.alpaca.markets host. Confirmed field names: quotes use 'bp'/'ap' for
# bid/ask price, greeks come as {delta, gamma, rho, theta, vega}, and implied
# volatility is a separate top-level 'impliedVolatility' field.
ALPACA_OPTIONS_DATA_URL = "https://data.alpaca.markets/v1beta1"
EMAILJS_SERVICE   = os.environ.get("EMAILJS_SERVICE", "service_rucosmz")
EMAILJS_TEMPLATE  = os.environ.get("EMAILJS_TEMPLATE", "template_qajvk5t")
EMAILJS_PUBLIC    = os.environ.get("EMAILJS_PUBLIC", "i9a72iQL0ChaDHoZL")
# Private key: required when EmailJS "strict mode" is on for server-side sends.
# Set EMAILJS_PRIVATE in Render (never put the key in the code).
EMAILJS_PRIVATE   = os.environ.get("EMAILJS_PRIVATE", "")
# Separate EmailJS template for the Saturday weekly summary. If this isn't set
# the summary falls back to the trade-alert template (message in the Reason row).
EMAILJS_WEEKLY_TEMPLATE = os.environ.get("EMAILJS_WEEKLY_TEMPLATE", "")
ALERT_EMAIL       = os.environ.get("ALERT_EMAIL", "pinnacleperformancetax@gmail.com")

# Shared secret for state-changing routes (placing orders, starting/stopping
# engines, changing settings). Set this in Render's environment variables —
# it is NOT hardcoded here. Until you set it, these routes stay open and a
# warning is logged on every protected request, so nothing breaks before you
# configure it, but you should set API_KEY as soon as possible.
API_KEY = os.environ.get("API_KEY", "")


def _safe_err(e):
    """Log the real error; tell the caller only that something went wrong."""
    logger.error(f"{request.path}: {type(e).__name__}: {str(e)[:200]}")
    return jsonify({"error": "server error"}), 500

# Input checks for values that get placed into outgoing Alpaca URLs.
_SYMBOL_RE = re.compile(r'^[A-Za-z0-9.\-]{1,12}$')
_CONTRACT_RE = re.compile(r'^[A-Za-z0-9\-]{1,40}$')       # OCC option symbol or Alpaca contract id
_ISO_RE = re.compile(r'^[0-9TZ:.+\-]{0,40}$')              # ISO date/time text only

@app.after_request
def _security_headers(resp):
    resp.headers.setdefault("X-Content-Type-Options", "nosniff")
    resp.headers.setdefault("X-Frame-Options", "DENY")
    resp.headers.setdefault("Referrer-Policy", "no-referrer")
    resp.headers.setdefault("Strict-Transport-Security", "max-age=31536000; includeSubDomains")
    resp.headers.setdefault("Cache-Control", "no-store")
    return resp

def require_api_key(fn):
    @wraps(fn)
    def wrapper(*args, **kwargs):
        if not _has_valid_api_key() and not _is_owner(current_user()):
            return jsonify({"error": "unauthorized"}), 401
        return fn(*args, **kwargs)
    return wrapper

MARKET_SCAN_LIST = ['AAPL','TSLA','NVDA','SPY','QQQ','MSFT','AMD','META','GOOGL','AMZN','NFLX','SOFI','PLTR','RIVN','COIN','SMCI','ARM','UBER','ORCL','JPM','V','DIS','BAC','CRM','PANW','MA','ABT','DHR','TJX','DAL','UAL','DXCM']

RULES = {
    'maxDailyLoss': 30, 'maxTrades': 999, 'maxPositionSize': 200,
    # Per-stock daily loss: once ONE stock is down this many dollars today, the
    # engine stops BUYING that stock until tomorrow and keeps trading the rest.
    # The account-wide maxDailyLoss above stays the hard stop for everything.
    'maxDailyLossPerStock': 15,
    # Stop-loss as a % below the average entry price, not flat dollars: a $9
    # stop was ~3% on a $300 stock but ~60% on a $15 one, so it protected
    # expensive stocks and barely existed for cheap ones.
    'maxLossPct': 4, 'takeProfitTarget': 30,
    'minConfidence': 30, 'maxVolatility': 90, 'minSyncScore': 30, 'maxSharesPerStock': 5, 'takeProfitPct': 15,
    # Scale-out: tiered profit-taking instead of an all-or-nothing exit at
    # takeProfitPct. Tier 1 and 2 sell a FRACTION of the position's original
    # size (not current size — see engine_state['scale_state']) once each
    # gain threshold is crossed; tier 3 always sells whatever remains. A
    # stop-loss hit (maxLossPct) still exits the FULL position
    # immediately regardless of tiers — partial exits are for locking in
    # gains, not for softening a loss.
    'scaleOutTier1Pct': 5,  'scaleOutTier1Frac': 0.34,
    'scaleOutTier2Pct': 10, 'scaleOutTier2Frac': 0.33,
    'scaleOutTier3Pct': 15,  # sells 100% of whatever's left at this gain
    # Anti-churn cooldown (minutes): after the engine BUYS a stock it ignores
    # AI sell signals on it for this long; after it SELLS a stock it won't buy
    # it back for this long. Stop-losses and profit scale-outs ignore the
    # buy-side cooldown (they always fire). 0 turns the cooldown off.
    'cooldownMinutes': 30,
}

engine_state = {
    'running': False, 'weekly_trades': [], 'today_pl': 0.0,
    'last_date': '', 'week_key': '', 'scan_log': [], 'trade_log': [],
    'last_weekly_email_week': '',
    # Active risk level — one of RISK_PROFILES' keys. Persisted so a restart
    # keeps it; RULES itself is rebuilt from this at boot (see below load_state()).
    'risk_level': 'balanced',
    # Per-stock overrides: {'AAPL': 'aggressive'}. A stock not listed here uses
    # the account-wide risk_level above.
    'symbol_risk': {},
    # Plain-language version of the scan_log, for customers rather than
    # debugging. scan_log stays exactly as-is (engineer-readable, e.g.
    # "confluence 3/4 agree [trend:✓, momentum:✗...]") since that detail has
    # been genuinely useful for real debugging. This is a parallel, friendlier
    # feed populated only at genuinely decision-relevant moments (a trade
    # placed, or a meaningful block) — not every intermediate skip reason.
    'customer_feed': [],
    # Per-symbol scale-out tracking: {'SYMBOL': {'origin_qty': int, 'tiers_hit': [bool,bool]}}
    # origin_qty is the largest size the position has reached — tier fractions
    # are computed against it, not the shrinking current qty, so "sell 1/3"
    # means 1/3 of the original position, not 1/3 of what's left after a
    # previous partial sell. Rebases (and un-hits tiers) if scaling in grows
    # the position past its previous origin_qty. Cleared entirely once a
    # position fully closes, so a fresh entry later starts clean.
    'scale_state': {},
}

congress_state = {
    'running': False, 'last_scan': '', 'trade_log': [], 'scan_log': [],
    'copied_trades': [],
}

# ---- State persistence ----
# engine_state and congress_state previously lived only in memory, so any
# server restart (a redeploy, a crash, Render's free-tier spin-down after
# inactivity) silently wiped them — including congress_state['copied_trades'],
# the guard that stops congress_scan() from re-buying the same ticker twice in
# one day. On 2026-09-27 this caused GOOGL and AMZN to be bought 4x each in
# one day, one extra buy per redeploy, because the guard kept resetting.
#
# This writes both state dicts to a JSON file on disk after every change and
# reloads them on boot. IMPORTANT LIMITATION: Render's free-tier filesystem is
# ephemeral on a fresh deploy (a new code push wipes local files, not just
# memory) — so this protects against restarts *without* a code change (crash,
# spin-down/wake, manual restart), which is the common case, but a real
# redeploy still starts from blank state. For durability across every kind of
# restart including deploys, state would need to live in an external store
# (Postgres/Redis) rather than a local file — worth doing when the
# multi-tenant rebuild happens.
STATE_FILE = os.environ.get("STATE_FILE_PATH", "/tmp/precision_alpha_state.json")
_state_lock = threading.Lock()
seedsim_state = {'sims': {}}   # Seed-sized pretend accounts (calm / focused); saved with the rest of the state

# ---- Durable copy in Supabase (survives deploys) ----
# The local file above is wiped by every deploy. If SUPABASE_URL and
# SUPABASE_SERVICE_KEY are set on Render, the same state is ALSO written to one
# row of a Supabase table (default: app_state, row id 'main') and read back on
# boot, so vault settings, withdrawals, the chosen risk level, cooldowns and
# the Congress de-dupe list all survive a redeploy. Plain REST calls, no extra
# package. Writes happen in a background thread at most every ~3 seconds and
# NEVER block or break trading: a failure is logged and retried on the next save.
SUPABASE_URL = os.environ.get("SUPABASE_URL", "").strip().rstrip("/")
# Forgiving about how the URL was typed: a bare project id like "abcdxyz" or
# "abcdxyz.supabase.co" becomes "https://abcdxyz.supabase.co".
if SUPABASE_URL and not SUPABASE_URL.startswith(("http://", "https://")):
    SUPABASE_URL = "https://" + (SUPABASE_URL if "." in SUPABASE_URL else SUPABASE_URL + ".supabase.co")
SUPABASE_SERVICE_KEY = os.environ.get("SUPABASE_SERVICE_KEY", "").strip()
SUPABASE_TABLE = os.environ.get("SUPABASE_STATE_TABLE", "app_state")
SUPABASE_ROW = os.environ.get("SUPABASE_STATE_ROW", "main")
_remote = {'enabled': bool(SUPABASE_URL and SUPABASE_SERVICE_KEY), 'dirty': False, 'pid': None,
           'last_ok': None, 'last_error': None, 'saves': 0, 'loaded_from': 'nothing yet'}
_remote_lock = threading.Lock()

def _reset_remote_after_fork():
    """A forked worker doesn't inherit the writer thread; let it start its own."""
    global _remote_lock
    _remote_lock = threading.Lock()
    _remote['pid'] = None
try:
    os.register_at_fork(after_in_child=_reset_remote_after_fork)
except Exception:
    pass

def _sb_headers(extra=None):
    h = {"apikey": SUPABASE_SERVICE_KEY}
    # Newer "sb_secret_..." keys are not JWTs and go in the apikey header alone;
    # the older "service_role" key (a long eyJ... JWT) also goes in Authorization.
    if not SUPABASE_SERVICE_KEY.startswith("sb_"):
        h["Authorization"] = f"Bearer {SUPABASE_SERVICE_KEY}"
    if extra:
        h.update(extra)
    return h

def _remote_load():
    """The saved state dict from Supabase, or None (not configured / no row / error)."""
    if not _remote['enabled']:
        return None
    try:
        r = requests.get(f"{SUPABASE_URL}/rest/v1/{SUPABASE_TABLE}", headers=_sb_headers(),
                         params={'id': f'eq.{SUPABASE_ROW}', 'select': 'data'}, timeout=10)
        if not r.ok:
            _remote['last_error'] = f"load HTTP {r.status_code}: {r.text[:120]}"
            logger.error(f"Supabase state load failed: {_remote['last_error']}")
            return None
        rows = r.json()
        return rows[0].get('data') if rows else None
    except Exception as e:
        _remote['last_error'] = f"load: {str(e)[:120]}"
        logger.error(f"Supabase state load failed: {e}")
        return None

def _remote_writer():
    while True:
        time.sleep(3)
        if not _remote['dirty']:
            continue
        _remote['dirty'] = False
        if _remote['last_error'] and time.time() - _remote.get('err_ts', 0) < 30:
            _remote['dirty'] = True  # last save failed: wait 30s before trying again (no log spam)
            continue
        try:
            with _state_lock:
                payload = {'engine_state': engine_state, 'congress_state': congress_state, 'seedsim_state': seedsim_state, '_saved_at': time.time()}
                body = json.dumps({'id': SUPABASE_ROW, 'data': payload,
                                   'updated_at': datetime.utcnow().isoformat() + 'Z'})
            r = requests.post(f"{SUPABASE_URL}/rest/v1/{SUPABASE_TABLE}",
                              headers=_sb_headers({'Content-Type': 'application/json',
                                                   'Prefer': 'resolution=merge-duplicates'}),
                              data=body, timeout=15)
            if r.ok:
                _remote['saves'] += 1
                _remote['last_ok'] = datetime.utcnow().strftime('%Y-%m-%d %H:%M:%S UTC')
                _remote['last_error'] = None
            else:
                _remote['dirty'] = True  # try again later
                _remote['err_ts'] = time.time()
                _remote['last_error'] = f"save HTTP {r.status_code}: {r.text[:120]}"
                logger.error(f"Supabase state save failed: {_remote['last_error']}")
        except Exception as e:
            _remote['dirty'] = True
            _remote['err_ts'] = time.time()
            _remote['last_error'] = f"save: {str(e)[:120]}"
            logger.error(f"Supabase state save failed: {e}")

def _remote_kick():
    """Mark state changed and make sure this process has a writer thread."""
    if not _remote['enabled']:
        return
    _remote['dirty'] = True
    if _remote['pid'] != os.getpid():
        with _remote_lock:
            if _remote['pid'] != os.getpid():
                _remote['pid'] = os.getpid()
                threading.Thread(target=_remote_writer, daemon=True).start()

# ---- Login (Supabase email + password) ------------------------------------
# The dashboard signs people in with Supabase and sends their access token on
# every request. We verify that token with Supabase itself (no extra library),
# and for now only the OWNER's account may see or control the engine. Anyone
# else who signs up gets an account but no access to your trading data.
#
# REQUIRE_LOGIN=1 (Render environment) turns enforcement on for every /api/
# route. It is OFF by default so nothing breaks until the login is proven.
# The old X-API-Key keeps working as a second way in (scripts, emergencies).
SUPABASE_PUBLISHABLE_KEY = os.environ.get("SUPABASE_PUBLISHABLE_KEY", "sb_publishable_AiHOWwrehmi2eTOX-OVwmg_llh_-oih").strip()
OWNER_EMAIL = os.environ.get("OWNER_EMAIL", ALERT_EMAIL).strip().lower()
# Fails CLOSED: login is required unless you deliberately set REQUIRE_LOGIN=0.
REQUIRE_LOGIN = os.environ.get("REQUIRE_LOGIN", "1").strip() != "0"
_auth_cache = {}  # token -> (expires_at, user_dict_or_None)

def _verify_token(token):
    """Asks Supabase who this token belongs to. Cached briefly so the dashboard's
    15-second polling doesn't turn into a Supabase call every time."""
    if not token or not SUPABASE_URL:
        return None
    now = time.time()
    hit = _auth_cache.get(token)
    if hit and hit[0] > now:
        return hit[1]
    user = None
    ttl = 30  # failures are remembered only briefly
    try:
        r = requests.get(f"{SUPABASE_URL}/auth/v1/user", timeout=8,
                         headers={"apikey": SUPABASE_PUBLISHABLE_KEY, "Authorization": f"Bearer {token}"})
        if r.ok:
            user = r.json()
            ttl = 300
        elif r.status_code not in (401, 403):
            logger.warning(f"login check: Supabase answered HTTP {r.status_code}")
            ttl = 5
    except Exception as e:
        logger.warning(f"login check failed: {e}")
        ttl = 5
    if len(_auth_cache) > 500:
        _auth_cache.clear()
    _auth_cache[token] = (now + ttl, user)
    return user

def _bearer_token():
    h = request.headers.get("Authorization", "")
    return h[7:].strip() if h.lower().startswith("bearer ") else ""

def current_user():
    """The signed-in Supabase user for this request, or None."""
    return _verify_token(_bearer_token())

def _is_owner(user):
    if not user:
        return False
    email = str(user.get("email") or "").strip().lower()
    confirmed = bool(user.get("email_confirmed_at") or user.get("confirmed_at"))
    return bool(email) and email == OWNER_EMAIL and confirmed

def _has_valid_api_key():
    import hmac
    return bool(API_KEY) and hmac.compare_digest(request.headers.get("X-API-Key", "").encode(), API_KEY.encode())

@app.before_request
def _enforce_login():
    if not REQUIRE_LOGIN:
        return None
    if request.method == "OPTIONS" or not request.path.startswith("/api/"):
        return None
    if request.path == "/api/auth/me" or request.path.startswith("/api/alpaca/") or request.path.startswith("/api/me/"):
        return None  # these routes check the caller themselves (customers are not owners)
    if _has_valid_api_key() or _is_owner(current_user()):
        return None
    return jsonify({"error": "login required"}), 401

@app.route("/api/auth/me")
def auth_me():
    """Who am I, and may I see the trading data? The dashboard calls this right after sign-in."""
    user = current_user()
    if not user:
        return jsonify({"signed_in": False, "is_owner": False, "login_required": REQUIRE_LOGIN}), 401
    return jsonify({"signed_in": True, "email": user.get("email"), "is_owner": _is_owner(user),
                    "login_required": REQUIRE_LOGIN})

# ---- Customers: connect their own Alpaca account ("Connect with Alpaca") ----
# Any confirmed, signed-in user may connect THEIR OWN Alpaca account. This does NOT
# give customers access to your dashboard or your engine (those stay owner-only).
# The Alpaca token is encrypted with TOKEN_ENC_KEY before it is stored in Supabase and
# is never sent back to the browser. Until ALPACA_CLIENT_ID / ALPACA_CLIENT_SECRET /
# TOKEN_ENC_KEY are set (and Alpaca has approved the app) these routes answer
# "not configured" and nothing else changes.
ALPACA_CLIENT_ID = os.environ.get("ALPACA_CLIENT_ID", "").strip()
ALPACA_CLIENT_SECRET = os.environ.get("ALPACA_CLIENT_SECRET", "").strip()
ALPACA_REDIRECT_URI = os.environ.get("ALPACA_REDIRECT_URI", "https://api.precisionalphaai.com/api/alpaca/callback").strip()
ALPACA_OAUTH_ENV = os.environ.get("ALPACA_OAUTH_ENV", "paper").strip() or "paper"   # paper only until real-money is approved
TOKEN_ENC_KEY = os.environ.get("TOKEN_ENC_KEY", "").strip()
APP_URL = os.environ.get("APP_URL", "https://precisionalphaai.com").strip().rstrip("/")
# Master switch for trading on customers' accounts. Stays OFF (customers can save settings but
# cannot turn trading on) until you set CUSTOMER_ENGINE=1 in Render after legal review.
CUSTOMER_ENGINE_ENABLED = os.environ.get("CUSTOMER_ENGINE", "").strip() == "1"
ALPACA_AUTHORIZE_URL = "https://app.alpaca.markets/oauth/authorize"
ALPACA_TOKEN_URL = "https://api.alpaca.markets/oauth/token"
ALPACA_PAPER_ACCOUNT_URL = "https://paper-api.alpaca.markets/v2/account"
ALPACA_LIVE_ACCOUNT_URL = "https://api.alpaca.markets/v2/account"

def _fernet():
    """Encryption helper, or None if the library or key isn't set up yet."""
    if not TOKEN_ENC_KEY:
        return None
    try:
        from cryptography.fernet import Fernet
        return Fernet(TOKEN_ENC_KEY.encode())
    except Exception as e:
        logger.error(f"TOKEN_ENC_KEY / cryptography problem: {type(e).__name__}")
        return None

def _alpaca_connect_ready():
    return bool(ALPACA_CLIENT_ID and ALPACA_CLIENT_SECRET and TOKEN_ENC_KEY and _fernet() and SUPABASE_URL and SUPABASE_SERVICE_KEY)

def _state_secret():
    import hashlib
    return hashlib.sha256(("state:" + TOKEN_ENC_KEY).encode()).digest()

def _sign_state(user_id):
    """Short-lived, tamper-proof 'who started this' marker for the Alpaca round trip."""
    import base64, hmac, hashlib, secrets
    body = base64.urlsafe_b64encode(json.dumps({"u": user_id, "t": int(time.time()), "n": secrets.token_hex(8)}).encode()).decode().rstrip("=")
    sig = hmac.new(_state_secret(), body.encode(), hashlib.sha256).hexdigest()
    return body + "." + sig

def _read_state(state, max_age=900):
    import base64, hmac, hashlib
    try:
        body, sig = str(state).rsplit(".", 1)
        good = hmac.new(_state_secret(), body.encode(), hashlib.sha256).hexdigest()
        if not hmac.compare_digest(sig, good):
            return None
        data = json.loads(base64.urlsafe_b64decode(body + "=" * (-len(body) % 4)).decode())
        if time.time() - int(data["t"]) > max_age:
            return None
        return data.get("u")
    except Exception:
        return None

def _confirmed_user():
    """Any signed-in user whose email is confirmed (not just the owner)."""
    u = current_user()
    if u and u.get("id") and (u.get("email_confirmed_at") or u.get("confirmed_at")):
        return u
    return None

def _sb_rows(table, params):
    r = requests.get(f"{SUPABASE_URL}/rest/v1/{table}", headers=_sb_headers(), params=params, timeout=10)
    if not r.ok:
        raise RuntimeError(f"{table} read failed (HTTP {r.status_code})")
    return r.json()

def _sb_upsert(table, row):
    r = requests.post(f"{SUPABASE_URL}/rest/v1/{table}", timeout=10, data=json.dumps(row),
                      headers=_sb_headers({"Content-Type": "application/json", "Prefer": "resolution=merge-duplicates"}))
    if not r.ok:
        raise RuntimeError(f"{table} write failed (HTTP {r.status_code})")

def get_user_alpaca_token(user_id):
    """The user's decrypted Alpaca token, or None. For the per-user engine in a later step."""
    f = _fernet()
    if not f:
        return None
    rows = _sb_rows("alpaca_connections", {"user_id": f"eq.{user_id}", "select": "token_encrypted,env,revoked_at"})
    if not rows or not rows[0].get("token_encrypted") or rows[0].get("revoked_at"):
        return None
    try:
        return f.decrypt(rows[0]["token_encrypted"].encode()).decode()
    except Exception:
        return None

@app.route("/api/alpaca/status")
def alpaca_status():
    u = _confirmed_user()
    if not u:
        return jsonify({"error": "login required"}), 401
    out = {"configured": _alpaca_connect_ready(), "connected": False, "env": ALPACA_OAUTH_ENV,
           "customer_engine": CUSTOMER_ENGINE_ENABLED,
           "risk_options": {k: {"label": v["label"], "description": v["description"]} for k, v in RISK_PROFILES.items()}}
    if out["configured"]:
        try:
            rows = _sb_rows("alpaca_connections", {"user_id": f"eq.{u['id']}", "select": "env,connected_at,revoked_at,token_encrypted"})
            if rows and rows[0].get("token_encrypted") and not rows[0].get("revoked_at"):
                out.update(connected=True, env=rows[0].get("env") or "paper", connected_at=rows[0].get("connected_at"))
            st = _sb_rows("user_settings", {"user_id": f"eq.{u['id']}", "select": "risk_level,engine_enabled"})
            if st:
                out["settings"] = st[0]
        except Exception as e:
            logger.error(f"alpaca status failed: {e}")
            out["error"] = "could not read your connection status"
    return jsonify(out)

@app.route("/api/alpaca/connect", methods=["POST"])
def alpaca_connect():
    u = _confirmed_user()
    if not u:
        return jsonify({"error": "login required"}), 401
    if not _alpaca_connect_ready():
        return jsonify({"error": "not configured", "message": "Connecting an Alpaca account is not available yet."}), 503
    from urllib.parse import urlencode
    q = urlencode({"response_type": "code", "client_id": ALPACA_CLIENT_ID, "redirect_uri": ALPACA_REDIRECT_URI,
                   "state": _sign_state(u["id"]), "scope": "trading", "env": ALPACA_OAUTH_ENV})
    return jsonify({"url": f"{ALPACA_AUTHORIZE_URL}?{q}"})

@app.route("/api/alpaca/callback")
def alpaca_callback():
    """Alpaca sends the customer's browser back here. No login header can be present on a
    redirect, so the signed 'state' proves which signed-in user started the connection."""
    from flask import redirect
    def back(result):
        return redirect(f"{APP_URL}/?alpaca={result}")
    if request.args.get("error") or not request.args.get("code"):
        return back("cancelled")
    if not _alpaca_connect_ready():
        return back("error")
    uid = _read_state(request.args.get("state", ""))
    if not uid:
        return back("error")
    try:
        tr = requests.post(ALPACA_TOKEN_URL, timeout=15, data={
            "grant_type": "authorization_code", "code": request.args["code"], "client_id": ALPACA_CLIENT_ID,
            "client_secret": ALPACA_CLIENT_SECRET, "redirect_uri": ALPACA_REDIRECT_URI})
        if not tr.ok:
            logger.error(f"Alpaca token exchange failed: HTTP {tr.status_code}")
            return back("error")
        token = tr.json().get("access_token")
        if not token:
            return back("error")
        env = ALPACA_OAUTH_ENV
        chk = requests.get(ALPACA_PAPER_ACCOUNT_URL if env == "paper" else ALPACA_LIVE_ACCOUNT_URL,
                           headers={"Authorization": f"Bearer {token}"}, timeout=10)
        if not chk.ok:
            logger.error(f"Alpaca account check failed: HTTP {chk.status_code}")
            return back("error")
        _sb_upsert("alpaca_connections", {"user_id": uid, "env": env, "token_encrypted": _fernet().encrypt(token.encode()).decode(),
                                          "scope": tr.json().get("scope"), "connected_at": datetime.utcnow().isoformat() + "Z", "revoked_at": None})
        logger.info(f"Alpaca account connected for user {str(uid)[:8]}…")
        return back("connected")
    except Exception as e:
        logger.error(f"Alpaca callback failed: {type(e).__name__}: {e}")
        return back("error")

@app.route("/api/me/settings", methods=["POST"])
def my_settings_save():
    """A customer saves THEIR OWN risk level and trading on/off switch. Turning trading on
    needs: the master switch (CUSTOMER_ENGINE=1), a connected paper account, and nothing else."""
    u = _confirmed_user()
    if not u:
        return jsonify({"error": "login required"}), 401
    if not (SUPABASE_URL and SUPABASE_SERVICE_KEY):
        return jsonify({"error": "not configured"}), 503
    body = request.get_json(silent=True) or {}
    row = {"user_id": u["id"], "updated_at": datetime.utcnow().isoformat() + "Z"}
    if "risk_level" in body:
        if body["risk_level"] not in RISK_PROFILES:
            return jsonify({"error": "unknown risk level"}), 400
        row["risk_level"] = body["risk_level"]
    if "engine_enabled" in body:
        want = body["engine_enabled"]
        if not isinstance(want, bool):
            return jsonify({"error": "engine_enabled must be true or false"}), 400
        if want:
            if not CUSTOMER_ENGINE_ENABLED:
                return jsonify({"error": "not available yet", "message": "Trading for customer accounts is not switched on yet. Your other settings were not changed."}), 409
            try:
                connected = bool(get_user_alpaca_token(u["id"]))
            except Exception:
                connected = False
            if not connected:
                return jsonify({"error": "not connected", "message": "Connect your Alpaca account first."}), 409
        row["engine_enabled"] = want
    if len(row) == 2:
        return jsonify({"error": "nothing to save"}), 400
    try:
        _sb_upsert("user_settings", row)
    except Exception as e:
        logger.error(f"saving customer settings failed: {e}")
        return jsonify({"error": "could not save, try again"}), 500
    return jsonify({"ok": True, "saved": {k: v for k, v in row.items() if k not in ("user_id", "updated_at")}})


@app.route("/api/alpaca/disconnect", methods=["POST"])
def alpaca_disconnect():
    u = _confirmed_user()
    if not u:
        return jsonify({"error": "login required"}), 401
    if not _alpaca_connect_ready():
        return jsonify({"error": "not configured"}), 503
    try:
        _sb_upsert("alpaca_connections", {"user_id": u["id"], "token_encrypted": None, "revoked_at": datetime.utcnow().isoformat() + "Z"})
        _sb_upsert("user_settings", {"user_id": u["id"], "engine_enabled": False})   # disconnecting always turns trading off
    except Exception as e:
        logger.error(f"alpaca disconnect failed: {e}")
        return jsonify({"error": "could not disconnect, try again"}), 500
    return jsonify({"ok": True, "note": "We removed our copy of your connection. Also remove this app in your Alpaca account settings to fully revoke access."})


def save_state():
    try:
        with _state_lock:
            with open(STATE_FILE, 'w') as f:
                json.dump({'engine_state': engine_state, 'congress_state': congress_state,
                           'seedsim_state': seedsim_state, '_saved_at': time.time()}, f)
    except Exception as e:
        logger.error(f"Failed to save state: {e}")
    _remote_kick()

# ---- Risk levels ----
# Each level overwrites a bundle of RULES together so they stay coherent
# (a tight stop with loose profit targets, or the reverse, is a classic
# way to lose money by accident). 'balanced' is EXACTLY the values the app
# has been running on (except the stop, now a 4% stop instead of a flat
# $9/share — see RULES), so choosing it changes almost nothing.
#
# 'confluence_offset' shifts how many signals must agree: -1 requires one
# fewer (more trades), +1 requires one more (fewer, higher-conviction
# trades). The result never drops below 2 signals in any level.
#
# These numbers are starting points, not backtested constants — same
# caveat as the confluence thresholds and scale-out tiers. Hard rails that
# NO level can turn off: the bear-market block on new buys, the daily loss
# limit (it scales, but always exists), no shorting, and the position cap.
RISK_PROFILES = {
    'conservative': {
        'label': 'Conservative',
        'description': 'Smaller positions, tighter stops, takes profit earlier, and needs more signals to agree before buying.',
        'rules': {
            'maxDailyLoss': 20, 'maxDailyLossPerStock': 10, 'maxSharesPerStock': 3, 'maxLossPct': 2.5,
            'minConfidence': 50, 'maxVolatility': 70, 'minSyncScore': 50,
            'scaleOutTier1Pct': 3, 'scaleOutTier2Pct': 6, 'scaleOutTier3Pct': 9,
            'takeProfitPct': 9,
        },
        'confluence_offset': 1,
    },
    'balanced': {
        'label': 'Balanced',
        'description': 'The default. Moderate position sizes, stops, and profit targets.',
        'rules': {
            'maxDailyLoss': 30, 'maxDailyLossPerStock': 15, 'maxSharesPerStock': 5, 'maxLossPct': 4,
            'minConfidence': 30, 'maxVolatility': 90, 'minSyncScore': 30,
            'scaleOutTier1Pct': 5, 'scaleOutTier2Pct': 10, 'scaleOutTier3Pct': 15,
            'takeProfitPct': 15,
        },
        'confluence_offset': 0,
    },
    'aggressive': {
        'label': 'Aggressive',
        'description': 'Larger positions, wider stops, lets winners run further, and acts on fewer confirming signals. More trades, bigger swings both ways.',
        'rules': {
            'maxDailyLoss': 60, 'maxDailyLossPerStock': 30, 'maxSharesPerStock': 8, 'maxLossPct': 7,
            'minConfidence': 25, 'maxVolatility': 95, 'minSyncScore': 25,
            'scaleOutTier1Pct': 8, 'scaleOutTier2Pct': 16, 'scaleOutTier3Pct': 25,
            'takeProfitPct': 25,
        },
        'confluence_offset': -1,
    },
}

def apply_risk_profile(level):
    """Overwrite RULES with the chosen level's bundle. Returns True if the
    level exists. Deliberately does not log (it runs at import time, before
    log_scan exists) — callers that want a log line add their own."""
    prof = RISK_PROFILES.get(level)
    if not prof:
        return False
    RULES.update(prof['rules'])
    engine_state['risk_level'] = level
    return True

def level_for(symbol):
    """Risk level in effect for one stock: its own override if it has one,
    otherwise the account-wide level."""
    override = engine_state.get('symbol_risk', {}).get(str(symbol).upper())
    return override if override in RISK_PROFILES else engine_state.get('risk_level', 'balanced')

def has_override(symbol):
    return str(symbol).upper() in engine_state.get('symbol_risk', {})

def rules_for(symbol):
    """RULES as they apply to this one stock. Per-stock settings come from the
    stock's override level if it has one. maxDailyLoss is deliberately NOT
    overridden per stock — it's measured across the whole account — and
    neither are maxTrades / maxPositionSize, which aren't part of any level."""
    r = dict(RULES)
    if has_override(symbol):
        prof = RISK_PROFILES.get(level_for(symbol))
        if prof:
            r.update({k: v for k, v in prof['rules'].items() if k != 'maxDailyLoss'})
    return r

def confluence_offset_for(symbol=None):
    prof = RISK_PROFILES.get(level_for(symbol) if symbol else engine_state.get('risk_level', 'balanced'))
    return prof['confluence_offset'] if prof else 0

def level_tag(symbol):
    """' [Aggressive]' for a stock with its own override, else '' — appended to
    log lines so it's obvious why one stock is being treated differently."""
    return f" [{RISK_PROFILES[level_for(symbol)]['label']}]" if has_override(symbol) else ""

def load_state():
    """Restore from whichever copy is NEWER: the local file (survives restarts)
    or Supabase (also survives deploys). Falls back to starting fresh."""
    file_data, file_t = None, 0.0
    try:
        if os.path.exists(STATE_FILE):
            with open(STATE_FILE, 'r') as f:
                file_data = json.load(f)
            file_t = float(file_data.get('_saved_at') or os.path.getmtime(STATE_FILE))
    except Exception as e:
        logger.error(f"Failed to read state file: {e}")
        file_data = None
    remote_data = _remote_load()
    remote_t = float((remote_data or {}).get('_saved_at') or 0) if remote_data else 0.0
    if remote_data and (file_data is None or remote_t >= file_t):
        data, src = remote_data, 'Supabase'
    elif file_data is not None:
        data, src = file_data, STATE_FILE
    else:
        _remote['loaded_from'] = 'nothing (fresh start)'
        logger.info("No saved state found — starting fresh")
        return
    try:
        engine_state.update(data.get('engine_state', {}))
        congress_state.update(data.get('congress_state', {}))
        seedsim_state.update(data.get('seedsim_state', {}) or {})
        _remote['loaded_from'] = src
        logger.info(f"✅ Restored state from {src} — congress copied_trades: {len(congress_state.get('copied_trades', []))}, engine running: {engine_state.get('running')}")
    except Exception as e:
        logger.error(f"Failed to load state, starting fresh: {e}")

load_state()
# RULES isn't persisted (it resets on every deploy), but the chosen level is —
# rebuild RULES from it so a restart or redeploy keeps the user's setting.
if not apply_risk_profile(engine_state.get('risk_level', 'balanced')):
    apply_risk_profile('balanced')

_engine_started = False
_congress_started = False

def get_week_key():
    d = datetime.now(pytz.timezone('America/New_York'))
    return f"{d.year}-W{d.isocalendar()[1]}"

_clock_cache = {'ts': 0.0, 'is_open': None}

def is_market_hours():
    """True only when the market is actually open.

    Previously this only compared the clock to 9:30-16:00 and never checked the
    day of the week, so the engines "traded" all weekend: orders queued while the
    market was closed, then all filled at Monday's open at once. Now it asks
    Alpaca's market clock (handles weekends AND holidays), cached for 60s, and
    falls back to a weekday-aware local check if the clock call fails."""
    now = time.time()
    if _clock_cache['is_open'] is not None and now - _clock_cache['ts'] < 60:
        return _clock_cache['is_open']
    try:
        r = requests.get(f"{ALPACA_BASE_URL}/clock", headers=alpaca_hdrs(), timeout=5)
        if r.ok:
            is_open = bool(r.json().get('is_open'))
            _clock_cache['ts'] = now
            _clock_cache['is_open'] = is_open
            return is_open
    except Exception as e:
        logger.warning(f"Alpaca clock lookup failed, using local fallback: {e}")
    est = datetime.now(pytz.timezone('America/New_York'))
    return _local_market_open(est)

def _nth_weekday(year, month, weekday, n):
    """Date of the n-th given weekday of a month (n=-1 means the last one)."""
    from datetime import date as _d
    if n > 0:
        d = _d(year, month, 1)
        d += timedelta(days=(weekday - d.weekday()) % 7 + 7 * (n - 1))
        return d
    d = _d(year + (month == 12), (month % 12) + 1, 1) - timedelta(days=1)
    return d - timedelta(days=(d.weekday() - weekday) % 7)

def _easter(year):
    a, b, c = year % 19, year // 100, year % 100
    d, e = b // 4, b % 4
    f = (b + 8) // 25
    g = (b - f + 1) // 3
    h = (19 * a + b - d - g + 15) % 30
    i, k = c // 4, c % 4
    l = (32 + 2 * e + 2 * i - h - k) % 7
    m = (a + 11 * h + 22 * l) // 451
    month = (h + l - 7 * m + 114) // 31
    day = ((h + l - 7 * m + 114) % 31) + 1
    from datetime import date as _d
    return _d(year, month, day)

def _nyse_holidays(year):
    """Full-day NYSE closures for a year (backup list only; Alpaca's clock is the real source)."""
    from datetime import date as _d
    def observed(d):
        if d.weekday() == 5:
            return d - timedelta(days=1)
        if d.weekday() == 6:
            return d + timedelta(days=1)
        return d
    hol = {
        observed(_d(year, 1, 1)),
        _nth_weekday(year, 1, 0, 3),            # Martin Luther King Jr. Day
        _nth_weekday(year, 2, 0, 3),            # Presidents Day
        _easter(year) - timedelta(days=2),      # Good Friday
        _nth_weekday(year, 5, 0, -1),           # Memorial Day
        observed(_d(year, 6, 19)),              # Juneteenth
        observed(_d(year, 7, 4)),               # Independence Day
        _nth_weekday(year, 9, 0, 1),            # Labor Day
        _nth_weekday(year, 11, 3, 4),           # Thanksgiving
        observed(_d(year, 12, 25)),             # Christmas
    }
    # A Saturday New Year's Day is not observed on the Friday before.
    if _d(year, 1, 1).weekday() == 5:
        hol.discard(_d(year - 1, 12, 31))
    return hol

def _nyse_early_close(d):
    """True on days the market closes at 1:00 PM (backup list only)."""
    from datetime import date as _d
    if d == _nth_weekday(d.year, 11, 3, 4) + timedelta(days=1):    # day after Thanksgiving
        return True
    if d.month == 12 and d.day == 24 and d.weekday() < 5:
        return True
    if d.month == 7 and d.day == 3 and d.weekday() < 5 and _d(d.year, 7, 4).weekday() < 5:
        return True
    return False

def _local_market_open(est):
    """Backup check used only when Alpaca's clock can't be reached: weekends, US market holidays,
    1 PM early closes, and the 9:30-4:00 window."""
    if est.weekday() >= 5:
        return False
    d = est.date()
    if d in _nyse_holidays(d.year):
        return False
    close_h = 13 if _nyse_early_close(d) else 16
    h, m = est.hour, est.minute
    return (h > 9 or (h == 9 and m >= 30)) and h < close_h

def _minutes_to_close(est=None):
    """Minutes left until today's close (4:00 PM, or 1:00 PM on early-close days), New York time.
    Negative once the close has passed. Used by the live account's near-close buy cutoff."""
    est = est or datetime.now(pytz.timezone('America/New_York'))
    close_h = 13 if _nyse_early_close(est.date()) else 16
    return (close_h * 60) - (est.hour * 60 + est.minute) - (est.second / 60.0)

def _parse_cutoff_minutes(raw, default_minutes=12 * 60):
    """'12:00' / '12' / '12:30' -> minutes after midnight (New York time).
    'off' / '0' / 'none' / 'false' -> None (switched off). Blank/garbage -> default."""
    v = str(raw if raw is not None else "").strip().lower()
    if v == "":
        return default_minutes
    if v in ("off", "0", "none", "false", "no", "disabled"):
        return None
    try:
        if ":" in v:
            h, m = v.split(":", 1)
            mins = int(h) * 60 + int(m)
        else:
            mins = int(float(v) * 60)
        return mins if 0 < mins <= 24 * 60 else default_minutes
    except Exception:
        return default_minutes

# The paper engine's own buys stop at this time (default noon New York time). Sells, stop-losses and
# profit-taking keep running. Why: in 1,539 paper trades, buys after noon won ~29-37% (morning buys ~56%).
# Switch off on Render with PAPER_NO_BUY_AFTER=off, or change the time, e.g. PAPER_NO_BUY_AFTER=13:30.
PAPER_NO_BUY_AFTER_MIN = _parse_cutoff_minutes(os.environ.get("PAPER_NO_BUY_AFTER"))

def _paper_buy_cutoff_passed(est=None, cutoff=None):
    cutoff = PAPER_NO_BUY_AFTER_MIN if cutoff is None else cutoff
    if cutoff is None:
        return False
    est = est or datetime.now(pytz.timezone('America/New_York'))
    return (est.hour * 60 + est.minute) >= cutoff

def _cutoff_label(mins):
    if mins is None:
        return None
    h, m = divmod(int(mins), 60)
    return f"{(h % 12) or 12}:{m:02d} {'AM' if h < 12 else 'PM'}"

def reset_if_needed():
    today = datetime.now(pytz.timezone('America/New_York')).strftime('%Y-%m-%d')
    changed = False
    if engine_state['last_date'] != today:
        engine_state['today_pl'] = 0.0
        engine_state['last_date'] = today
        changed = True
    wk = get_week_key()
    if engine_state['week_key'] != wk:
        engine_state['weekly_trades'] = []
        engine_state['week_key'] = wk
        changed = True
    if changed:
        save_state()

_open_eq = {'date': None, 'val': None}

def get_opening_equity():
    """Account equity at today's 9:30 AM ET open, from Alpaca's portfolio
    history (so a server restart can't lose it). None if there is no bar for
    today's open yet (pre-market, weekend) or the lookup failed.

    Why: Alpaca's own `last_equity` is the 4:00 PM close. Measuring "today's
    loss" from it counted after-hours and overnight price moves, so the daily
    loss limit could trip before the market even opened (Oct 7: -$120.80 shown
    while the account was +$3.81 since the night before)."""
    tz = pytz.timezone('America/New_York')
    today = datetime.now(tz).strftime('%Y-%m-%d')
    if _open_eq['date'] == today and _open_eq['val'] is not None:
        return _open_eq['val']
    try:
        r = requests.get(f"{ALPACA_BASE_URL}/account/portfolio/history", headers=alpaca_hdrs(),
                         params={'period': '1D', 'timeframe': '15Min',
                                 'intraday_reporting': 'market_hours', 'pnl_reset': 'per_day'},
                         timeout=10)
        if r.ok:
            d = r.json()
            for t, e in zip(d.get('timestamp') or [], d.get('equity') or []):
                if e is None:
                    continue
                bar = datetime.fromtimestamp(t, tz)
                if bar.strftime('%Y-%m-%d') == today and (bar.hour, bar.minute) >= (9, 30):
                    _open_eq['date'], _open_eq['val'] = today, float(e)
                    return _open_eq['val']
        else:
            logger.warning(f"portfolio history lookup failed: HTTP {r.status_code}")
    except Exception as e:
        logger.warning(f"opening equity lookup failed: {e}")
    return None

def get_real_today_pl():
    """Today's P&L = current equity minus equity at today's 9:30 AM open."""
    try:
        res = requests.get(f"{ALPACA_BASE_URL}/account", headers=alpaca_hdrs(), timeout=10)
        if not res.ok:
            return engine_state['today_pl']
        data = res.json()
        equity = float(data.get('equity', 0))
        base = get_opening_equity()
        if base is None:
            est = datetime.now(pytz.timezone('America/New_York'))
            if est.weekday() < 5 and (est.hour, est.minute) >= (9, 35):
                # Market has been open a few minutes but the open couldn't be
                # read: fall back to the prior close (the strict, old behavior)
                # rather than quietly switching the loss limit off.
                base = float(data.get('last_equity', equity))
            else:
                base = equity  # pre-market / weekend: nothing has happened today
        return equity - base
    except:
        return engine_state['today_pl']

_pl_cache = {'ts': 0.0, 'val': 0.0}
def cached_real_today_pl():
    """get_real_today_pl() with a 15s cache, so status polling doesn't add an
    Alpaca call per request."""
    now = time.time()
    if now - _pl_cache['ts'] < 15:
        return _pl_cache['val']
    val = get_real_today_pl()
    _pl_cache['ts'], _pl_cache['val'] = now, val
    return val

def alpaca_hdrs():
    return {'APCA-API-KEY-ID': ALPACA_KEY, 'APCA-API-SECRET-KEY': ALPACA_SECRET, 'Content-Type': 'application/json'}

def get_exposure(symbol):
    """Returns (held_qty, pending_buy_qty, pending_sell_qty) for a symbol, or
    None if Alpaca can't be reached (callers must then SKIP the trade).

    The old cap check only looked at filled shares, so orders that were queued
    but not yet filled were invisible: every scan saw "holding 0/5" and bought
    again. held_qty is signed (negative = short)."""
    held = 0
    try:
        r = requests.get(f"{ALPACA_BASE_URL}/positions/{symbol}", headers=alpaca_hdrs(), timeout=10)
        if r.status_code == 404:
            held = 0
        elif r.ok:
            held = int(float(r.json().get('qty', 0)))
        else:
            return None
        o = requests.get(f"{ALPACA_BASE_URL}/orders?status=open&symbols={symbol}&limit=100", headers=alpaca_hdrs(), timeout=10)
        if not o.ok:
            return None
        pending_buy = pending_sell = 0
        for order in o.json():
            q = int(float(order.get('qty') or 0))
            if order.get('side') == 'buy':
                pending_buy += q
            elif order.get('side') == 'sell':
                pending_sell += q
        return held, pending_buy, pending_sell
    except Exception as e:
        logger.error(f"Exposure lookup failed for {symbol}: {e}")
        return None

def log_scan(msg):
    est = datetime.now(pytz.timezone('America/New_York'))
    entry = f"{est.strftime('%I:%M:%S %p')} — {msg}"
    engine_state['scan_log'].insert(0, entry)
    engine_state['scan_log'] = engine_state['scan_log'][:50]
    logger.info(msg)
    try:
        _note_why_not(msg)
    except Exception:
        pass

# ---- "Why not?": the latest decision for each scanned stock, in plain English ----
# Built by reading the scan log lines as they are written, so the engine's own
# rules are untouched. Resets on restart (it only describes the latest scan).
why_not = {}
_WHY_SYM = re.compile(r'^\S+\s+([A-Z][A-Z0-9.]{0,5})\s+\u2014\s+(.*)$')
_WHY_ORDER = re.compile(r'ORDER PLACED \((.*?)\): (BUY|SELL) (\d+) ([A-Z][A-Z0-9.]*) @ \$([\d.]+)')

def _why_plain(text):
    """Returns (kind, plain English) for one scan-log reason, or None to ignore it.
    kind: 'skip' (didn't act), 'passed' (cleared the checks), 'traded'."""
    t = text.strip()
    m = re.match(r'blocked \(C:(\d+) V:(\d+) S:(\d+)\)', t)
    if m:
        c, v, sy = (int(x) for x in m.groups())
        bad = []
        if c < RULES['minConfidence']: bad.append(f"confidence {c} (needs {RULES['minConfidence']} or more)")
        if v > RULES['maxVolatility']: bad.append(f"volatility {v} (must be {RULES['maxVolatility']} or less)")
        if sy < RULES['minSyncScore']: bad.append(f"sync score {sy} (needs {RULES['minSyncScore']} or more)")
        return 'skip', "The AI read wasn't strong enough: " + ('; '.join(bad) if bad else f"confidence {c}, volatility {v}, sync {sy}") + "."
    m = re.match(r'confluence (\d+)/(\d+) \(need (\d+)\)(?: \[(.*)\])?', t)
    if m:
        a, b, need, det = m.group(1), m.group(2), m.group(3), m.group(4) or ''
        no = [x.split(':')[0].strip() for x in det.split(',') if x.strip().endswith('\u2717')]
        return 'skip', f"Only {a} of {b} signals agreed, and it needs {need}." + (f" Not agreeing: {', '.join(no)}." if no else '')
    m = re.match(r'confluence (\d+)/(\d+) agree', t)
    if m:
        return 'passed', f"Signals agreed ({m.group(1)} of {m.group(2)}), so it cleared the buy checks."
    if t.startswith('buy signal ignored: market regime'):
        return 'skip', "The overall market is trending down, so new buys are paused for every stock."
    m = re.match(r'max (\d+) shares held/pending', t)
    if m:
        return 'skip', f"Already holding the maximum of {m.group(1)} shares, so it won't buy more."
    m = re.match(r'(BUY|SELL) signal ignored: (?:sold|bought) it recently, cooldown (\d+) more min', t)
    if m:
        if m.group(1) == 'BUY':
            return 'skip', f"Cooling off: the engine sold this stock recently, so it waits about {m.group(2)} more minutes before buying it again."
        return 'skip', f"Cooling off: the engine bought this stock recently, so it ignores AI sell signals for about {m.group(2)} more minutes (the stop-loss still works)."
    m = re.match(r'down \$([\d.]+) today \(per-stock limit \$(\d+)', t)
    if m:
        return 'skip', f"Down ${m.group(1)} today, past the ${m.group(2)} per-stock limit, so no more buys of it today."
    if t.startswith('SELL signal but no long shares'):
        return 'skip', "The AI said sell, but you don't hold any shares and shorting is off."
    if t.startswith("couldn't verify position"):
        return 'skip', "Couldn't check your position and open orders, so it skipped to be safe."
    if t.startswith('no confluence signals'):
        return 'skip', "Not enough data to score this stock right now."
    if t.startswith('market closed during this scan'):
        return 'skip', "The market closed during the scan, so no order was placed."
    if t.startswith('trading-account cap'):
        return 'skip', "Skipped: buying more would put more money at risk than the trading account holds."
    if t.startswith('order failed'):
        return 'skip', "Alpaca rejected the order."
    m = re.match(r'(BUY|SELL) signal \((.*?)\)\. Placing', t)
    if m:
        return 'passed', f"{m.group(1).capitalize()} signal passed all checks ({m.group(2).lower()}). Order being placed."
    if t.startswith('bullish sentiment boost') or t.startswith('bearish sentiment'):
        return None
    return None

def _why_set(sym, kind, plain):
    est = datetime.now(pytz.timezone('America/New_York'))
    why_not[sym] = {'kind': kind, 'plain': plain, 'time': est.strftime('%I:%M %p')}

def _note_why_not(msg):
    m = _WHY_ORDER.search(msg)
    if m:
        label, side, qty, sym, price = m.groups()
        _why_set(sym, 'traded', f"{'Bought' if side == 'BUY' else 'Sold'} {qty} at ${float(price):.2f} ({label.lower()}).")
        return
    m = _WHY_SYM.match(msg)
    if not m:
        return
    sym, rest = m.groups()
    out = _why_plain(rest)
    if out:
        _why_set(sym, out[0], out[1])

def log_customer(msg):
    """Plain-language feed entry — see engine_state['customer_feed'] comment."""
    est = datetime.now(pytz.timezone('America/New_York'))
    entry = f"{est.strftime('%I:%M %p')} — {msg}"
    engine_state['customer_feed'].insert(0, entry)
    engine_state['customer_feed'] = engine_state['customer_feed'][:50]

# ---- Plain-language templates for customer-facing explanations ----
# Each takes the same data the technical log already has and turns it into
# a sentence a non-technical user can actually read and trust, rather than
# engineer shorthand like "confluence 3/4 [trend:✓, momentum:✗...]".
def explain_confluence_pass(symbol, agreeing, total, action_label, regime_label):
    signal_word = "signal" if agreeing == 1 else "signals"
    if action_label == 'SCALING IN':
        return f"📈 {symbol} — Added to the position. {agreeing} of {total} {signal_word} confirmed again, so we're building up gradually instead of all at once."
    return f"🆕 {symbol} — New position opened. {agreeing} of {total} {signal_word} lined up ({regime_label} market)."

def explain_confluence_block(symbol, agreeing, total, required, regime_label):
    signal_word = "signal" if total == 1 else "signals"
    return f"⏸ {symbol} — Skipped for now. Only {agreeing} of {total} {signal_word} confirmed (needed {required}), and conditions are {regime_label.lower()}. Waiting for stronger agreement."

def explain_regime_blocked(symbol, regime_label):
    return f"🛑 {symbol} — Buy signal ignored. The overall market is trending down right now ({regime_label}), so we're not opening new positions until it recovers."

def explain_sell_signal(symbol, qty):
    return f"📉 {symbol} — Sold {qty} share(s). The AI's read on this one turned negative."

def explain_stop_loss(symbol, qty, pct_gain):
    return f"🛑 {symbol} — Closed the position ({qty} shares). It dropped past your loss limit ({pct_gain:.1f}%), so we exited to protect your capital."

def explain_scale_out_tier(symbol, sell_qty, pct_gain, tier_num):
    ordinal = {1: "first", 2: "second"}.get(tier_num, str(tier_num))
    return f"💰 {symbol} — Took some profit. Sold {sell_qty} share(s) after a +{pct_gain:.1f}% gain (the {ordinal} profit-taking step) — locking in gains while letting the rest of the position ride."

def explain_scale_out_final(symbol, qty, pct_gain):
    return f"✅ {symbol} — Closed out the rest of the position ({qty} shares) at +{pct_gain:.1f}% gain. Full profit locked in."

def log_congress(msg):
    est = datetime.now(pytz.timezone('America/New_York'))
    entry = f"{est.strftime('%I:%M:%S %p')} — {msg}"
    congress_state['scan_log'].insert(0, entry)
    congress_state['scan_log'] = congress_state['scan_log'][:50]
    logger.info(f"[CONGRESS] {msg}")

def send_email(subject, body_text, template_params_override=None, template_id=None):
    """Generic email sender via EmailJS. Logs the real response on failure —
    previously this fired the request and never checked whether EmailJS
    actually accepted it, so a rejection (very common for server-side calls:
    many EmailJS accounts have 'Strict Origin Check' enabled, which blocks
    requests with no browser Origin header — exactly what a backend call is)
    failed completely silently."""
    try:
        params = {
            "to_email": ALERT_EMAIL,
            "subject": subject,
            "trade_reason": body_text,
        }
        if template_params_override:
            params.update(template_params_override)
        payload = {
            "service_id": EMAILJS_SERVICE, "template_id": (template_id or EMAILJS_TEMPLATE), "user_id": EMAILJS_PUBLIC,
            "template_params": params
        }
        if EMAILJS_PRIVATE:
            payload["accessToken"] = EMAILJS_PRIVATE
        else:
            logger.warning("EMAILJS_PRIVATE is not set - EmailJS strict mode will reject server-side emails")
        res = requests.post("https://api.emailjs.com/api/v1.0/email/send", json=payload, timeout=10)
        if not res.ok:
            logger.error(f"Email failed: HTTP {res.status_code} — {res.text[:300]}")
            return False, f"HTTP {res.status_code} — {res.text[:300]}"
        logger.info("✉️ Email sent successfully")
        return True, f"EmailJS accepted it (sent to {ALERT_EMAIL})"
    except Exception as e:
        logger.error(f"Email failed: {e}")
        return False, str(e)

def _usd(x):
    x = float(x or 0)
    return f"-${abs(x):,.2f}" if x < 0 else f"${x:,.2f}"

def send_trade_alert(symbol, side, qty, price, reason, verdict, test=False):
    """Fills in every row of the Trade Alert card. Only used for rare, important
    events (stop-loss exits) so it can't burn through EmailJS's monthly limit."""
    est = datetime.now(pytz.timezone('America/New_York'))
    price = float(price or 0)
    qty = int(qty or 0)
    r = RULES
    params = {
        "trade_symbol": symbol,
        "trade_side": side.upper(),
        "trade_qty": str(qty),
        "trade_price": f"${price:,.2f}",
        "trade_total": f"${price * qty:,.2f}",
        "trade_reason": reason,
        "trade_verdict": verdict,
        "trade_time": est.strftime('%Y-%m-%d %I:%M %p') + " ET",
        "stop_loss": f"${price * (1 - r['maxLossPct'] / 100):,.2f}" if price else "",
        "take_profit": f"${price * (1 + r['scaleOutTier3Pct'] / 100):,.2f}" if price else "",
    }
    prefix = "TEST - " if test else ""
    return send_email(f"🤖 Precision Alpha: {prefix}{verdict} — {side.upper()} {qty} {symbol}", reason, params)

def _week_fills_summary():
    """This week's FILLED orders straight from Alpaca (Monday 00:00 ET onward), so the
    weekly email matches the dashboard. The old internal list missed scale-outs and
    stop-loss sells. Returns (buys, sells, per_symbol, capped) or None on failure."""
    try:
        est = datetime.now(pytz.timezone('America/New_York'))
        monday = (est - timedelta(days=est.weekday())).replace(hour=0, minute=0, second=0, microsecond=0)
        after = monday.astimezone(pytz.utc).strftime('%Y-%m-%dT%H:%M:%SZ')
        r = requests.get(f"{ALPACA_BASE_URL}/orders", headers=alpaca_hdrs(), timeout=15,
                         params={"status": "closed", "after": after, "limit": 500, "direction": "desc"})
        if not r.ok:
            return None
        orders = r.json()
        buys = sells = 0
        per = {}
        for o in orders:
            if o.get('status') != 'filled':
                continue
            sym = o.get('symbol', '?')
            qty = int(float(o.get('filled_qty') or o.get('qty') or 0))
            d = per.setdefault(sym, {'buy': 0, 'sell': 0})
            if o.get('side') == 'buy':
                buys += 1; d['buy'] += qty
            else:
                sells += 1; d['sell'] += qty
        return buys, sells, per, len(orders) >= 500
    except Exception as e:
        logger.error(f"week fills summary failed: {e}")
        return None

def build_weekly_params():
    """Everything the weekly-summary template needs, as separate fields."""
    est = datetime.now(pytz.timezone('America/New_York'))
    led = _ledger()
    wk = get_week_key()
    trades = engine_state.get('weekly_trades', [])
    buys = len([t for t in trades if t.get('side', 'buy') == 'buy'])
    sells = len(trades) - buys
    wf = _week_fills_summary()
    if wf:
        buys, sells = wf[0], wf[1]
    try:
        today_pl = get_real_today_pl()
    except Exception:
        today_pl = 0.0
    banked_week = led['by_week'].get(wk, 0.0)
    return {
        "week_label": f"Week ending {est.strftime('%b %d, %Y')}",
        "banked_week": _usd(banked_week),
        "banked_since": _usd(led.get('total', 0.0)),
        "today_pl": _usd(today_pl),
        "trades_total": str(buys + sells),
        "trades_buys": str(buys),
        "trades_sells": str(sells),
        "summary_text": build_weekly_summary_text(),
    }

def send_weekly_email(test=False):
    est = datetime.now(pytz.timezone('America/New_York'))
    wp = build_weekly_params()
    prefix = "TEST - " if test else ""
    subject = f"📊 Precision Alpha: {prefix}Weekly Trading Summary — {est.strftime('%Y-%m-%d')}"
    # If there is no weekly template yet, the full text goes in the trade card's Reason row.
    return send_email(subject, wp["summary_text"], wp, template_id=(EMAILJS_WEEKLY_TEMPLATE or None))

@app.route("/api/email/test", methods=["POST"])
@require_api_key
def email_test():
    """Send a test email (kind = trade | weekly | plain) and report EmailJS's real answer."""
    kind = ((request.get_json(silent=True) or {}).get("kind") or "plain").lower()
    est = datetime.now(pytz.timezone('America/New_York'))
    template = EMAILJS_TEMPLATE
    if kind == "trade":
        ok, detail = send_trade_alert("AAPL", "sell", 5, 336.49,
            "TEST: stop-loss example. This is what a real stop-loss alert looks like.", "STOP-LOSS", test=True)
    elif kind == "weekly":
        template = EMAILJS_WEEKLY_TEMPLATE or EMAILJS_TEMPLATE
        ok, detail = send_weekly_email(test=True)
    else:
        ok, detail = send_email(f"✉️ Precision Alpha test email — {est.strftime('%Y-%m-%d %I:%M %p')} ET",
                                "This is a test from your Precision Alpha dashboard. If you can read this, email alerts work.")
    return jsonify({"ok": ok, "detail": detail, "to": ALERT_EMAIL, "kind": kind,
                    "service": EMAILJS_SERVICE, "template": template})

def build_weekly_summary_text():
    """Compose the Saturday weekly digest from this week's trades."""
    wf = _week_fills_summary()
    if wf:
        buys, sells, per, capped = wf
        lines = [f"Filled orders this week: {buys + sells}" + (" (500+, list capped)" if capped else "") +
                 f" — {buys} buys, {sells} sells\n", "By stock (shares bought / shares sold):"]
        for sym in sorted(per, key=lambda k: -(per[k]['buy'] + per[k]['sell'])):
            lines.append(f"  • {sym}: bought {per[sym]['buy']}, sold {per[sym]['sell']}")
        try:
            lines.append(f"\nToday's P&L: {_usd(get_real_today_pl())}")
        except Exception:
            pass
        return "\n".join(lines)
    trades = engine_state.get('weekly_trades', [])
    if not trades:
        return "No trades were placed this week."
    lines = [f"Weekly trading summary — {len(trades)} trade(s) this week:\n"]
    by_source = {}
    for t in trades:
        src = t.get('source', 'unknown')
        by_source.setdefault(src, []).append(t)
    for src, items in by_source.items():
        lines.append(f"\n{src.upper()} ({len(items)} trade(s)):")
        for t in items:
            price = t.get('price', 0) or 0
            lines.append(f"  • {str(t.get('side', 'buy')).upper()} {t.get('qty')} {t.get('symbol')}" + (f" @ ${price:.2f}" if price else ""))
    real_pl = get_real_today_pl()
    lines.append(f"\nToday's P&L: {_usd(real_pl)}")
    return "\n".join(lines)

def check_and_send_weekly_email():
    """Fires once, on Saturday, summarizing the trading week — replaces the
    old per-trade emails for auto/congress trades, which were both spammy
    and silently failing (see send_email's docstring)."""
    est = datetime.now(pytz.timezone('America/New_York'))
    if est.weekday() != 5:  # Monday=0 ... Saturday=5
        return
    wk = get_week_key()
    if engine_state.get('last_weekly_email_week') == wk:
        return  # already sent this week
    ok, detail = send_weekly_email()
    if not ok:
        log_scan(f"⚠️ Weekly summary email failed: {detail[:120]}")
        return  # leave unmarked so the next check retries
    engine_state['last_weekly_email_week'] = wk
    save_state()
    log_scan("✉️ Weekly summary email sent")

# ---- Profit ledger: banked (realized) profit, tracked apart from money at risk ----
# Records the gain/loss each time the engine SELLS, from the position's average
# entry price and the price at the moment of the sell. Figures are ESTIMATES:
# market orders can fill a few cents away from that price. Not tracked: manual
# sells from the Trade page. Lives in engine_state, so like everything else in
# it, it is wiped by a fresh deploy ('since' shows when tracking began).
# UPDATE: no longer true for the totals. They are rebuilt from Alpaca's fill
# history (sync_ledger_from_fills below), so deploys and restarts don't lose them.
def _ledger():
    led = engine_state.setdefault('profit_ledger', {})
    led.setdefault('entries', [])
    led.setdefault('total', 0.0)
    led.setdefault('by_day', {})
    led.setdefault('by_week', {})
    led.setdefault('since', datetime.now(pytz.timezone('America/New_York')).strftime('%Y-%m-%d'))
    return led

def get_avg_entry(symbol):
    try:
        r = requests.get(f"{ALPACA_BASE_URL}/positions/{symbol}", headers=alpaca_hdrs(), timeout=10)
        if r.ok:
            v = float(r.json().get('avg_entry_price', 0))
            return v if v > 0 else None
    except Exception as e:
        logger.error(f"avg entry lookup failed for {symbol}: {e}")
    return None

def record_realized(symbol, qty, entry_price, exit_price, reason, source):
    """The ledger is now DERIVED from Alpaca's fill history (see
    sync_ledger_from_fills), not accumulated here, so a restart or deploy can't
    erase it and nothing is counted twice. Call sites stay as they are; this
    just makes the next read re-sync so a fresh sell shows up promptly."""
    _ledger_sync['ts'] = 0.0

# ---- Ledger from Alpaca fills ----
# Realized profit = FIFO match of every sell against the earlier buys of the same
# symbol, using Alpaca's own fill records (engine AND manual trades). History
# back to LEDGER_HISTORY_FROM is read only to price the shares; just sells on or
# after LEDGER_SINCE are counted. Options contracts are x100.
LEDGER_SINCE = os.environ.get('LEDGER_SINCE', '2026-10-06')
LEDGER_HISTORY_FROM = os.environ.get('LEDGER_HISTORY_FROM', '2026-08-01')
_OCC_RE = re.compile(r'^[A-Z]{1,6}\d{6}[CP]\d{8}$')
_fill_cache = {'fills': [], 'ids': set(), 'last_time': None}
_ledger_sync = {'ts': 0.0, 'ok': None, 'unmatched': 0.0, 'unmatched_rows': [], 'first_fill': None, 'fills': 0, 'last_sync': None,
                'attempts': 0, 'skipped_busy': 0, 'error': None, 'booted': time.time()}
_ledger_lock = threading.Lock()

def _reset_ledger_lock():
    """A forked worker can inherit this lock already 'taken' by a thread that
    doesn't exist in the child, which would block every sync forever."""
    global _ledger_lock
    _ledger_lock = threading.Lock()
try:
    os.register_at_fork(after_in_child=_reset_ledger_lock)
except Exception:
    pass

def _week_key_for(d):
    return f"{d.year}-W{d.isocalendar()[1]}"  # same format as get_week_key()

def _fetch_new_fills():
    """Reads fills we haven't seen yet (everything on the first call). Returns
    False if Alpaca couldn't be read."""
    params = {'direction': 'asc', 'page_size': 100,
              'after': _fill_cache['last_time'] or (LEDGER_HISTORY_FROM + 'T00:00:00Z')}
    for _ in range(80):  # 80 pages x 100 fills is far more than this account has
        r = requests.get(f"{ALPACA_BASE_URL}/account/activities/FILL", headers=alpaca_hdrs(), params=params, timeout=20)
        if not r.ok:
            logger.error(f"fill history lookup failed: HTTP {r.status_code}")
            return False
        rows = r.json()
        if not rows:
            return True
        for f in rows:
            fid = f.get('id')
            if fid in _fill_cache['ids']:
                continue  # `after` can repeat the last fill we already have
            _fill_cache['ids'].add(fid)
            _fill_cache['fills'].append(f)
            if f.get('transaction_time'):
                _fill_cache['last_time'] = f['transaction_time']
        if len(rows) < 100:
            return True
        params['page_token'] = rows[-1].get('id')
    return True

def _compute_realized(fills):
    """FIFO-match sells against earlier buys. Returns (events, unmatched_shares, unmatched_rows).
    One event per closing fill, with a share-weighted entry price. unmatched_rows lists
    each sell (or part of a sell) that had no earlier buy in the loaded history."""
    from collections import deque
    et = pytz.timezone('America/New_York')
    lots, events, unmatched, unmatched_rows = {}, [], 0.0, []
    for f in sorted(fills, key=lambda x: x.get('transaction_time') or ''):
        try:
            sym, q, p = f['symbol'], float(f['qty']), float(f['price'])
            t = datetime.fromisoformat(f['transaction_time'].replace('Z', '+00:00')).astimezone(et)
        except Exception:
            continue
        if q <= 0 or p <= 0:
            continue
        side = str(f.get('side', '')).lower()
        buying = side == 'buy'
        mult = 100 if _OCC_RE.match(sym) else 1
        dq = lots.setdefault(sym, deque())
        remaining, matched, cost, pnl = q, 0.0, 0.0, 0.0
        while remaining > 1e-9 and dq and ((buying and dq[0][0] < 0) or (not buying and dq[0][0] > 0)):
            lot_q, lot_p = dq[0]
            m = min(abs(lot_q), remaining)
            pnl += ((p - lot_p) if lot_q > 0 else (lot_p - p)) * m * mult
            cost += lot_p * m
            matched += m
            left = abs(lot_q) - m
            if left <= 1e-9:
                dq.popleft()
            else:
                dq[0] = [left if lot_q > 0 else -left, lot_p]
            remaining -= m
        if matched > 0:
            events.append({'dt': t, 'date': t.strftime('%Y-%m-%d'), 'time': t.strftime('%I:%M %p'),
                           'symbol': sym, 'qty': int(matched) if matched % 1 == 0 else round(matched, 2),
                           'entry': round(cost / matched, 2), 'exit': round(p, 2),
                           'pnl': round(pnl, 2), 'reason': 'Sold', 'source': 'alpaca'})
        if remaining > 1e-9:
            if buying:
                dq.append([remaining, p])
            elif side == 'sell_short':
                dq.append([-remaining, p])
            else:
                unmatched += remaining  # a sell whose buy is older than the history window
                unmatched_rows.append({'date': t.strftime('%Y-%m-%d'), 'time': t.strftime('%I:%M %p'),
                                       'symbol': sym, 'shares': round(remaining, 2), 'price': round(p, 2)})
    return events, unmatched, unmatched_rows

def sync_ledger_from_fills(max_age=60, force=False):
    """Rebuild the profit ledger from Alpaca's fill history (cached, incremental).
    Safe to call often: skips if synced within max_age seconds or if another
    sync is already running. A failed lookup keeps the last good ledger."""
    if not force and time.time() - _ledger_sync['ts'] < max_age:
        return
    lock = _ledger_lock  # keep this exact lock, even if ?sync=1 swaps in a new one meanwhile
    if not lock.acquire(blocking=False):
        _ledger_sync['skipped_busy'] += 1
        logger.info("📒 Ledger sync skipped — another sync is running")
        return
    _ledger_sync['attempts'] += 1
    try:
        ok = _fetch_new_fills()
        if not ok and not _fill_cache['fills']:
            _ledger_sync['ts'] = time.time() - max_age + 15  # retry in ~15s
            _ledger_sync['ok'] = False
            _ledger_sync['error'] = "couldn't read fill history from Alpaca"
            logger.error("📒 Ledger sync failed: couldn't read fill history from Alpaca")
            return
        events, unmatched, unmatched_rows = _compute_realized(_fill_cache['fills'])
        events = [e for e in events if e['date'] >= LEDGER_SINCE]
        led = _ledger()
        by_day, by_week = {}, {}
        for e in events:
            by_day[e['date']] = round(by_day.get(e['date'], 0.0) + e['pnl'], 2)
            wk = _week_key_for(e['dt'])
            by_week[wk] = round(by_week.get(wk, 0.0) + e['pnl'], 2)
        led['total'] = round(sum(e['pnl'] for e in events), 2)
        led['by_day'] = dict(sorted(by_day.items())[-30:])
        led['by_week'] = dict(list(by_week.items())[-12:])
        led['since'] = LEDGER_SINCE
        led['entries'] = [{k: v for k, v in e.items() if k != 'dt'} for e in reversed(events)][:300]
        _times = [f.get('transaction_time') for f in _fill_cache['fills'] if f.get('transaction_time')]
        _ledger_sync.update(ts=time.time(), ok=ok, unmatched=round(unmatched, 2),
                            unmatched_rows=unmatched_rows[-60:], first_fill=(min(_times) if _times else None),
                            fills=len(_fill_cache['fills']),
                            last_sync=datetime.now(pytz.timezone('America/New_York')).strftime('%Y-%m-%d %I:%M %p'),
                            error=None)
        logger.info(f"📒 Ledger synced: {len(_fill_cache['fills'])} fills, {len(events)} sells since {LEDGER_SINCE}, realized ${led['total']:.2f}")
        save_state()
    except Exception as e:
        import traceback
        logger.error(f"📒 Ledger sync failed: {e}\n{traceback.format_exc()}")
        _ledger_sync['ts'] = time.time() - max_age + 15
        _ledger_sync['ok'] = False
        _ledger_sync['error'] = f"{type(e).__name__}: {e}"[:300]
    finally:
        lock.release()

# ---- Vault: the at-risk "Trading account" vs. profit set aside ----
# Bookkeeping inside the app — no money moves at Alpaca. trading balance =
# starting amount + every banked gain/loss since tracking began - what has been
# swept to the vault. After each close, that day's banked profit is swept to the
# vault; a losing day just lowers the trading balance (the vault is never
# touched). Note the consequence: with the default rule the trading balance can
# only fall, since gains always move out. 'refill_first' changes that: profit
# first refills the trading account back up to its starting amount, and only
# the excess is swept. Optional 'cap_enabled' makes the engine refuse any buy
# that would push total invested (cost basis) above the trading balance.
def _vault():
    v = engine_state.setdefault('vault', {})
    v.setdefault('trading_start', 20000.0)
    v.setdefault('cap_enabled', False)
    v.setdefault('refill_first', False)
    v.setdefault('swept_total', 0.0)   # cumulative profit swept into the vault
    v.setdefault('moved_total', 0.0)   # cumulative moved from the vault back to the trading account
    v.setdefault('taken_out', 0.0)     # cumulative taken out of the vault (spent / withdrawn)
    v.setdefault('tax_pct', 0.0)       # % of each swept gain set aside for taxes (0 = off)
    v.setdefault('tax_reserved', 0.0)  # part of the vault currently set aside for taxes
    v.setdefault('swept', {})
    v.setdefault('history', [])
    return v

def vault_balance():
    """What the vault holds now. Derived from the three running totals so the
    pieces can never drift apart."""
    v = _vault()
    return round(v['swept_total'] - v['moved_total'] - v['taken_out'], 2)

def vault_trading_balance():
    """Start + all banked gains/losses - profit swept out + money moved back in.
    Taking money OUT of the vault deliberately doesn't change this."""
    sync_ledger_from_fills()
    v, led = _vault(), _ledger()
    return round(v['trading_start'] + led['total'] - v['swept_total'] + v['moved_total'], 2)

def _vault_history(kind, amount, note=''):
    est = datetime.now(pytz.timezone('America/New_York'))
    v = _vault()
    v['history'].insert(0, {'date': est.strftime('%Y-%m-%d'), 'time': est.strftime('%I:%M %p'),
                            'type': kind, 'amount': round(amount, 2), 'note': str(note)[:60]})
    v['history'] = v['history'][:100]

def vault_move(action, amount, note=''):
    """Move money out of the vault. action 'take_out' = it leaves (you spent or
    withdrew it); 'to_trading' = it becomes at-risk trading money again;
    'pay_taxes' = money set aside for taxes leaves the vault to pay them.
    take_out / to_trading can only use the part of the vault NOT set aside for
    taxes. Bookkeeping only. Raises ValueError with a user-readable message."""
    if action not in ('take_out', 'to_trading', 'pay_taxes'):
        raise ValueError("action must be 'take_out', 'to_trading' or 'pay_taxes'")
    try:
        amount = round(float(amount), 2)
    except (TypeError, ValueError):
        raise ValueError("amount must be a number")
    if amount <= 0:
        raise ValueError("amount must be greater than zero")
    sweep_vault_if_due()  # so a just-closed day's profit is available
    v = _vault()
    bal = vault_balance()
    reserved = round(min(v['tax_reserved'], bal), 2)
    if action == 'pay_taxes':
        if amount > reserved + 0.001:
            raise ValueError(f"only ${reserved:,.2f} is set aside for taxes")
    else:
        free = round(bal - reserved, 2)
        if amount > free + 0.001:
            raise ValueError(f"only ${free:,.2f} of the vault is free to use (${reserved:,.2f} is set aside for taxes)")
    if action == 'to_trading':
        v['moved_total'] = round(v['moved_total'] + amount, 2)
    else:
        v['taken_out'] = round(v['taken_out'] + amount, 2)
    if action == 'pay_taxes':
        v['tax_reserved'] = round(max(0.0, v['tax_reserved'] - amount), 2)
    _vault_history(action, amount, note)
    save_state()
    return {"action": action, "amount": amount, "vault_balance": vault_balance(),
            "trading_balance": vault_trading_balance(), "tax_reserved": v['tax_reserved']}

def sweep_vault_if_due():
    """Idempotent: sweeps each completed trading day once. Today counts as
    complete after 4:05 PM ET."""
    try:
        sync_ledger_from_fills()
        v, led = _vault(), _ledger()
        est = datetime.now(pytz.timezone('America/New_York'))
        today = est.strftime('%Y-%m-%d')
        after_close = est.hour > 16 or (est.hour == 16 and est.minute >= 5)
        for day in list(led['by_day'].keys()):
            if day in v['swept'] or day > today or (day == today and not after_close):
                continue
            day_pnl = led['by_day'][day]
            amount = 0.0
            if day_pnl > 0:
                amount = day_pnl
                if v['refill_first']:
                    later = sum(p for d, p in led['by_day'].items() if d > day)
                    balance_end_of_day = v['trading_start'] + (led['total'] - later) - v['swept_total'] + v['moved_total']
                    amount = min(day_pnl, max(0.0, balance_end_of_day - v['trading_start']))
                amount = round(amount, 2)
            v['swept_total'] = round(v['swept_total'] + amount, 2)
            v['swept'][day] = amount
            if amount > 0 and v.get('tax_pct', 0) > 0:
                v['tax_reserved'] = round(v['tax_reserved'] + amount * v['tax_pct'] / 100.0, 2)   # gains only, never losses
            if amount > 0:
                _vault_history('sweep', amount, day)
            while len(v['swept']) > 60:
                v['swept'].pop(next(iter(v['swept'])))
            if amount > 0:
                log_scan(f"🏦 Vault sweep for {day}: ${amount:,.2f} moved from the trading account to the vault")
                log_customer(f"🏦 Set aside ${amount:,.2f} of {day}'s profit in your vault. It is no longer at risk.")
            save_state()
    except Exception as e:
        logger.error(f"vault sweep failed: {e}")

def get_invested_cost():
    """Total cost basis of open long positions, or None if it can't be read."""
    try:
        r = requests.get(f"{ALPACA_BASE_URL}/positions", headers=alpaca_hdrs(), timeout=10)
        if not r.ok:
            return None
        return round(sum(float(p.get('cost_basis', 0)) for p in r.json() if float(p.get('qty', 0)) > 0), 2)
    except Exception as e:
        logger.error(f"invested cost lookup failed: {e}")
        return None

def capital_cap_blocks(price):
    """Reason string if a buy of one share at `price` must be refused because
    it would take total invested above the trading balance; None if allowed.
    Does nothing unless the cap has been switched on. Fails CLOSED: if the
    invested amount can't be read, the buy is skipped."""
    v = _vault()
    if not v['cap_enabled']:
        return None
    balance = vault_trading_balance()
    invested = get_invested_cost()
    if invested is None:
        return "couldn't verify how much is invested"
    if invested + float(price) > balance:
        return f"${invested:,.0f} invested + ${float(price):,.2f} would exceed the ${balance:,.0f} trading balance"
    return None

def stock_today_pl(symbol, held, price, day_open):
    """How much one stock has made or lost TODAY, counting shares sold or bought
    today. Same idea as the account-wide figure (value now minus value at the
    9:30 open), just for one symbol:
        (shares held now x price) + today's sale proceeds - today's buy cost
        - (shares held at the open x today's opening price)
    Returns None when today's open isn't known. Approximate by a few cents:
    fills from the last minute may not be in the cache yet."""
    if not day_open:
        return None
    try:
        et = pytz.timezone('America/New_York')
        today = datetime.now(et).strftime('%Y-%m-%d')
        bought = sold = buy_cost = sale_proceeds = 0.0
        for f in _fill_cache['fills']:
            if f.get('symbol') != symbol:
                continue
            t = datetime.fromisoformat(f['transaction_time'].replace('Z', '+00:00')).astimezone(et)
            if t.strftime('%Y-%m-%d') != today:
                continue
            q, p = float(f['qty']), float(f['price'])
            if str(f.get('side', '')).lower() == 'buy':
                bought += q; buy_cost += q * p
            else:
                sold += q; sale_proceeds += q * p
        held_at_open = held - bought + sold
        return held * price + sale_proceeds - buy_cost - held_at_open * float(day_open)
    except Exception as e:
        logger.warning(f"per-stock P&L failed for {symbol}: {e}")
        return None

def note_trade(symbol, side):
    """Remember when the engine last bought/sold this symbol (for the cooldown).
    Stored in engine_state so it survives a restart (not a redeploy)."""
    try:
        engine_state.setdefault('cooldowns', {}).setdefault(symbol, {})[side] = time.time()
    except Exception as e:
        logger.warning(f"note_trade failed for {symbol}: {e}")

_cooldown_seed = {'ts': 0.0}

def _seed_cooldowns_from_fills():
    """Rebuild cooldown timers from Alpaca's own fill history, so they survive a
    redeploy/restart (memory and /tmp are wiped on deploy, Alpaca's records
    aren't). Looks only at fills inside the cooldown window and keeps whichever
    time is newer. Note: fills include MANUAL trades too, so a stock you just
    traded by hand also starts a cooldown for the engine's AI signals.
    Cheap: runs at most every 30 seconds and reuses the ledger's fill cache."""
    try:
        mins = RULES.get('cooldownMinutes', 0) or 0
        if mins <= 0 or time.time() - _cooldown_seed['ts'] < 30:
            return
        _cooldown_seed['ts'] = time.time()
        sync_ledger_from_fills(max_age=60)  # make sure recent fills are loaded
        cutoff = time.time() - mins * 60
        cds = engine_state.setdefault('cooldowns', {})
        for f in reversed(_fill_cache['fills']):  # newest first
            try:
                t = datetime.fromisoformat(f['transaction_time'].replace('Z', '+00:00')).timestamp()
            except Exception:
                continue
            if t < cutoff:
                break  # fills are oldest-to-newest, everything before this is older still
            sym = f.get('symbol') or ''
            if not sym or _OCC_RE.match(sym):
                continue  # stocks only; options aren't traded by the engine
            side = 'buy' if str(f.get('side', '')).lower() == 'buy' else 'sell'
            slot = cds.setdefault(sym, {})
            if t > slot.get(side, 0):
                slot[side] = t
    except Exception as e:
        logger.warning(f"cooldown seed failed: {e}")

def cooldown_left(symbol, last_side):
    """Minutes still left on the cooldown since the engine's last `last_side`
    ('buy' or 'sell') trade of this symbol; 0 if none/expired/disabled."""
    try:
        mins = RULES.get('cooldownMinutes', 0) or 0
        if mins <= 0:
            return 0
        _seed_cooldowns_from_fills()
        t = engine_state.get('cooldowns', {}).get(symbol, {}).get(last_side)
        if not t:
            return 0
        left = mins - (time.time() - t) / 60.0
        return left if left > 0 else 0
    except Exception:
        return 0

def _sell_shares(symbol, qty, current_price, reason, unrealized_pl_for_log, avg_entry=None):
    """Places the actual sell order and records it. Shared by the stop-loss,
    tiered scale-out, and final full-exit paths below so the order-placement
    and logging logic isn't duplicated three times."""
    log_scan(f"💰 {symbol} — {reason}. Selling {qty} share(s)...")
    sell = requests.post(f"{ALPACA_BASE_URL}/orders", headers=alpaca_hdrs(),
        json={"symbol": symbol, "qty": str(qty), "side": "sell", "type": "market", "time_in_force": "day"}, timeout=10)
    if sell.ok:
        log_scan(f"✅ SOLD {qty} {symbol} @ ${current_price:.2f} | {reason}")
        entry = f"{datetime.now(pytz.timezone('America/New_York')).strftime('%I:%M %p')} · AUTO SELL: {qty} {symbol} @ ${current_price:.2f} | {reason}"
        engine_state['trade_log'].insert(0, entry)
        engine_state['trade_log'] = engine_state['trade_log'][:50]
        engine_state['today_pl'] += unrealized_pl_for_log
        note_trade(symbol, 'sell')
        if avg_entry:
            record_realized(symbol, qty, avg_entry, current_price, reason, 'engine')
        save_state()
        if 'stop loss' in str(reason).lower():
            threading.Thread(target=send_trade_alert,
                             args=(symbol, 'sell', qty, current_price, f"Auto-sold at your loss limit. {reason}", 'STOP-LOSS'),
                             daemon=True).start()
        return True
    else:
        log_scan(f"❌ Failed to sell {symbol}")
        return False

# Trailing stop (PAPER engine only; the live account and customer accounts are not affected).
# Once a stock is up at least TRAIL_ARM_PCT over what you paid, the engine remembers its highest price and sells
# everything if it then falls TRAIL_PCT below that high. Fixes the gap where a gain between +5% and the fixed
# stop could fade away unsold. Env: TRAIL_STOP=0 turns it off; TRAIL_ARM_PCT (default 5); TRAIL_PCT (default 3).
def _trail_num(name, default):
    try:
        v = float(os.environ.get(name, "").strip() or default)
        return v if v > 0 else float(default)
    except Exception:
        return float(default)
# Overnight-gap guard (paper engine and Ideas approvals). Stops cannot sell inside an overnight gap, so the only real limit on gap
# losses is how much is held. Buys are refused when they would take one stock, or the whole account, over these dollar caps, and
# stocks that often gap are not scaled into. Existing positions are never force-sold by this; it only limits NEW buys.
GAP_GUARD_ON = os.environ.get("GAP_GUARD", "1").strip() != "0"
GAP_CAP_STOCK = _trail_num("GAP_CAP_STOCK", 1000)
GAP_CAP_TOTAL = _trail_num("GAP_CAP_TOTAL", 6000)
GAP_PRONE = set(x.strip().upper() for x in (os.environ.get("GAP_PRONE", "ARM,SMCI,DXCM,NOW") or "").split(",") if x.strip())

def gap_guard_check(symbol, add_dollars, held_qty, positions):
    """Pure. Reason string if a buy of add_dollars must be refused, else None. positions: {symbol: market value of longs}, or None if unreadable."""
    if not GAP_GUARD_ON:
        return None
    sym = str(symbol).upper()
    if sym in GAP_PRONE and held_qty and held_qty > 0:
        return f"{sym} often gaps down overnight, so the engine does not add to it"
    if positions is None:
        return "couldn't verify how much is held overnight"
    cur = float(positions.get(sym, 0.0))
    if cur + add_dollars > GAP_CAP_STOCK and cur > 0:
        return f"${cur:,.0f} of {sym} is held and the overnight cap per stock is ${GAP_CAP_STOCK:,.0f}"
    total = sum(positions.values())
    if total + add_dollars > GAP_CAP_TOTAL:
        return f"${total:,.0f} is held and the overnight cap for the whole account is ${GAP_CAP_TOTAL:,.0f}"
    return None

def gap_guard_blocks(symbol, add_dollars, held_qty=0):
    if not GAP_GUARD_ON:
        return None
    positions = None
    try:
        r = requests.get(f"{ALPACA_BASE_URL}/positions", headers=alpaca_hdrs(), timeout=10)
        if r.ok:
            positions = {}
            for p_ in r.json():
                if float(p_.get('qty', 0)) > 0:
                    positions[str(p_.get('symbol')).upper()] = abs(float(p_.get('market_value', 0)))
    except Exception as e:
        logger.warning(f"gap guard positions lookup: {e}")
    return gap_guard_check(symbol, add_dollars, held_qty, positions)

TRAIL_ENABLED = os.environ.get("TRAIL_STOP", "1").strip() != "0"
TRAIL_ARM_PCT = _trail_num("TRAIL_ARM_PCT", 5)
TRAIL_PCT = _trail_num("TRAIL_PCT", 3)

def check_and_sell_positions():
    """Stop-loss (full exit, unchanged) + tiered scale-out on profit (NEW):
    instead of one all-or-nothing take-profit at takeProfitPct, sells a
    fraction of the position at each of two earlier gain thresholds, then
    exits whatever remains at the final threshold. See RULES's
    scaleOutTier*Pct/Frac comment for the exact thresholds and engine_state's
    'scale_state' comment for how origin_qty/tiers_hit tracking works."""
    try:
        res = requests.get(f"{ALPACA_BASE_URL}/positions", headers=alpaca_hdrs(), timeout=10)
        if not res.ok:
            return
        positions = res.json()
        if not positions:
            return

        held_symbols = set()
        for pos in positions:
            symbol = pos.get('symbol')
            qty = abs(int(float(pos.get('qty', 0))))
            current_price = float(pos.get('current_price', 0))

            if qty == 0:
                continue
            if _OCC_RE.match(symbol or ''):
                continue          # option contracts have their own exit rules (hedge / covered-call code)
            if float(pos.get('qty', 0)) < 0:
                # Short positions: this logic assumes a long and would SELL
                # more (doubling the short). Shorting is disabled; cover manually.
                log_scan(f"⚠️ {symbol} — short position ({pos.get('qty')}), skipping auto-sell; cover manually")
                continue
            if _OCC_RE.match(symbol or ''):
                continue          # option contracts have their own exit rules (hedge_manage), not the stock stops
            held_symbols.add(symbol)

            r = rules_for(symbol)  # this stock's rules (its own level if it has an override)
            avg_entry = float(pos.get('avg_entry_price', 0))
            per_share_pl = current_price - avg_entry if avg_entry > 0 else 0
            pct_gain = ((current_price - avg_entry) / avg_entry * 100) if avg_entry > 0 else 0
            unrealized_pl = float(pos.get('unrealized_pl', 0))

            # --- Stop loss: unchanged, full immediate exit, clears scale tracking ---
            if avg_entry > 0 and pct_gain <= -r['maxLossPct']:
                reason = f"Stop loss: {pct_gain:.1f}% (limit -{r['maxLossPct']}%, ${per_share_pl:.2f}/share){level_tag(symbol)}"
                if _sell_shares(symbol, qty, current_price, reason, unrealized_pl, avg_entry=avg_entry):
                    engine_state['scale_state'].pop(symbol, None)
                    log_customer(explain_stop_loss(symbol, qty, pct_gain))
                    save_state()
                continue

            st = engine_state['scale_state'].setdefault(symbol, {'origin_qty': qty, 'tiers_hit': [False, False]})
            if qty > st['origin_qty']:
                # Position grew (scaled in further) past its previous high —
                # rebase tier fractions to the new size and re-arm both tiers.
                st['origin_qty'] = qty
                st['tiers_hit'] = [False, False]

            # --- Trailing stop: remember the high; once armed, sell everything on a TRAIL_PCT pullback ---
            if TRAIL_ENABLED and avg_entry > 0 and current_price > 0:
                hi = max(float(st.get('high') or 0), current_price)
                st['high'] = hi
                if (hi - avg_entry) / avg_entry * 100 >= TRAIL_ARM_PCT:
                    if not st.get('trail_armed'):
                        st['trail_armed'] = True
                        log_scan(f"🪢 {symbol} — trailing stop armed (high ${hi:.2f}, sells if it falls {TRAIL_PCT:g}% below the high)")
                        save_state()
                    if current_price <= hi * (1 - TRAIL_PCT / 100.0):
                        drop = (hi - current_price) / hi * 100
                        reason = f"Trailing stop: fell {drop:.1f}% from its high of ${hi:.2f} (still {pct_gain:+.1f}% vs your entry)"
                        if _sell_shares(symbol, qty, current_price, reason, unrealized_pl, avg_entry=avg_entry):
                            engine_state['scale_state'].pop(symbol, None)
                            log_customer(f"Sold {qty} {symbol}: it pulled back {drop:.1f}% from its high, so the trailing stop locked in the gain ({pct_gain:+.1f}% vs your entry).")
                            save_state()
                        continue

            # --- Crash-mode time limit: a position bought by crash mode is sold after CRASH_MAX_HOLD_DAYS ---
            cmeta = engine_state.get('crash_state', {}).get(symbol)
            if cmeta and (time.time() - float(cmeta.get('ts') or 0)) >= CRASH_MAX_HOLD_DAYS * 86400:
                reason = f"Crash-mode time limit: held {CRASH_MAX_HOLD_DAYS:g} days ({pct_gain:+.1f}% vs your entry)"
                if _sell_shares(symbol, qty, current_price, reason, unrealized_pl, avg_entry=avg_entry):
                    engine_state['scale_state'].pop(symbol, None)
                    engine_state['crash_state'].pop(symbol, None)
                    log_customer(f"Sold {qty} {symbol}: the crash-mode time limit ({CRASH_MAX_HOLD_DAYS:g} days) was reached.")
                    save_state()
                continue

            # --- Tiered scale-out on profit ---

            tier_defs = [
                (r['scaleOutTier1Pct'], r['scaleOutTier1Frac']),
                (r['scaleOutTier2Pct'], r['scaleOutTier2Frac']),
            ]
            for i, (tier_pct, tier_frac) in enumerate(tier_defs):
                if st['tiers_hit'][i] or pct_gain < tier_pct:
                    continue
                sell_qty = min(qty, max(1, round(st['origin_qty'] * tier_frac)))
                reason = f"Scale-out tier {i+1}: +{pct_gain:.1f}% (selling {int(tier_frac*100)}% of original {st['origin_qty']})"
                if _sell_shares(symbol, sell_qty, current_price, reason, unrealized_pl * (sell_qty / qty), avg_entry=avg_entry):
                    st['tiers_hit'][i] = True
                    log_customer(explain_scale_out_tier(symbol, sell_qty, pct_gain, i + 1))
                    save_state()
                break  # one tier action per scan — re-evaluate remaining qty next cycle

            # --- Final tier: exit whatever remains ---
            # Re-fetch qty is not needed here since a same-cycle partial sell
            # above already `break`s before reaching this — final-tier check
            # runs on next cycle's fresh position data, seeing the reduced qty.
            if pct_gain >= r['scaleOutTier3Pct']:
                reason = f"Scale-out final: +{pct_gain:.1f}%/share, closing remaining {qty}"
                if _sell_shares(symbol, qty, current_price, reason, unrealized_pl, avg_entry=avg_entry):
                    engine_state['scale_state'].pop(symbol, None)
                    log_customer(explain_scale_out_final(symbol, qty, pct_gain))
                    save_state()

        # Clean up tracking for anything no longer held at all (fully closed
        # by a manual sell, a stop-loss above, or the final tier above).
        # crash-mode tags: forget a symbol once it is no longer held (give a fresh order 2 hours to show up)
        cstate = engine_state.get('crash_state') or {}
        for s_ in [x for x in cstate if x not in held_symbols and time.time() - float(cstate[x].get('ts') or 0) > 7200]:
            cstate.pop(s_, None)
        stale = [s for s in engine_state['scale_state'] if s not in held_symbols]
        if stale:
            for s in stale:
                engine_state['scale_state'].pop(s, None)
            save_state()
    except Exception as e:
        logger.error(f"Auto-sell error: {e}")

# ---- AI health: tell the dashboard when the Anthropic API stops answering ----
# (e.g. credits ran out). Without this the engine silently stops reading
# signals and the only clue is the Render logs.
ai_health = {'fails': 0, 'kind': '', 'message': '', 'since': '', 'last_ok': ''}

def note_ai_ok():
    if ai_health['fails'] >= 3:
        log_scan("✅ AI responses are working again")
    ai_health['fails'] = 0
    ai_health['kind'] = ''
    ai_health['message'] = ''
    ai_health['since'] = ''
    ai_health['last_ok'] = datetime.now(pytz.timezone('America/New_York')).strftime('%Y-%m-%d %H:%M:%S')

def note_ai_failure(status, text):
    low = (text or '').lower()
    if 'credit balance' in low:
        kind, msg = 'billing', "Anthropic API credits ran out. Add credits at console.anthropic.com (Billing). Until then the engine can't score new buys or sells; stop-losses still work."
    elif status == 401:
        kind, msg = 'key', "Anthropic rejected the API key. Check ANTHROPIC_API_KEY in Render. Until fixed the engine can't score new buys or sells; stop-losses still work."
    elif status == 429:
        kind, msg = 'rate', "Anthropic is rate-limiting the engine. New buy/sell scoring may be slow or skipped."
    else:
        kind, msg = 'other', f"The AI service returned an error (HTTP {status}). New buy/sell scoring may be skipped."
    if ai_health['fails'] == 0:
        ai_health['since'] = datetime.now(pytz.timezone('America/New_York')).strftime('%Y-%m-%d %H:%M:%S')
    ai_health['fails'] += 1
    ai_health['kind'] = kind
    ai_health['message'] = msg
    if ai_health['fails'] == 3:
        log_scan(f"⚠️ AI problem: {msg}")

def get_sentiment(symbol):
    """Get sentiment score from recent news headlines using AI"""
    try:
        # Get recent news from Alpaca
        res = requests.get(
            f"https://data.alpaca.markets/v1beta1/news?symbols={symbol}&limit=5",
            headers=alpaca_hdrs(), timeout=10
        )
        if not res.ok:
            return None
        
        news_items = res.json().get('news', [])
        if not news_items:
            return None
        
        # Extract headlines
        headlines = [item.get('headline', '') for item in news_items if item.get('headline')]
        if not headlines:
            return None
        
        # Ask Claude to analyze sentiment
        headlines_text = "\n".join([f"- {h}" for h in headlines[:5]])
        sentiment_prompt = f"""Analyze the sentiment of these recent news headlines for {symbol} stock.
Headlines:
{headlines_text}

Respond ONLY with JSON (no markdown), matching this exact shape:
{{"sentiment": "bullish", "score": 42, "summary": "one sentence"}}
Where "sentiment" is one of: bullish, bearish, neutral. "score" is a number from -100 (very bearish) to 100 (very bullish)."""

        res = requests.post("https://api.anthropic.com/v1/messages",
            headers={"x-api-key": ANTHROPIC_API_KEY, "anthropic-version": "2023-06-01", "Content-Type": "application/json"},
            json={"model": "claude-haiku-4-5-20251001", "max_tokens": 150, "messages": [{"role": "user", "content": sentiment_prompt}]},
            timeout=15)
        if not res.ok:
            logger.error(f"Sentiment API error for {symbol}: HTTP {res.status_code} — {res.text[:300]}")
            note_ai_failure(res.status_code, res.text)
            return None
        body = res.json()
        if 'content' not in body:
            logger.error(f"Sentiment API returned no 'content' for {symbol}: {body}")
            return None
        text = body['content'][0]['text'].replace('```json','').replace('```','').strip()
        sentiment_data = json.loads(text)
        sentiment_data['headlines'] = headlines[:3]
        return sentiment_data
    except json.JSONDecodeError as e:
        logger.error(f"Sentiment JSON parse error for {symbol}: {e} — raw text was not valid JSON")
        return None
    except Exception as e:
        logger.error(f"Sentiment error for {symbol}: {e}")
        return None

def get_volume_data(symbol):
    """Get volume data for a symbol"""
    try:
        end = datetime.utcnow().isoformat() + 'Z'
        start = (datetime.utcnow() - timedelta(days=10)).isoformat() + 'Z'
        res = requests.get(
            f"{ALPACA_DATA_URL}/stocks/{symbol}/bars?timeframe=1Day&start={start}&end={end}&limit=10",
            headers=alpaca_hdrs(), timeout=10
        )
        if not res.ok:
            return None
        bars = res.json().get('bars', [])
        if len(bars) < 2:
            return None
        
        # Calculate volume metrics
        recent_vol = bars[-1].get('v', 0)
        avg_vol = sum(b.get('v', 0) for b in bars[:-1]) / max(len(bars) - 1, 1)
        vol_ratio = recent_vol / avg_vol if avg_vol > 0 else 1
        
        # Price momentum (5 day)
        oldest_close = bars[0].get('c', 0)
        newest_close = bars[-1].get('c', 0)
        momentum_5d = ((newest_close - oldest_close) / max(oldest_close, 1)) * 100
        
        # Intraday range
        high = bars[-1].get('h', 0)
        low = bars[-1].get('l', 0)
        close = bars[-1].get('c', 0)
        open_price = bars[-1].get('o', 0)
        
        return {
            'volume': recent_vol,
            'avg_volume': int(avg_vol),
            'volume_ratio': round(vol_ratio, 2),
            'momentum_5d': round(momentum_5d, 2),
            'high': high,
            'low': low,
            'close': close,
            'open': open_price,
            'above_open': close > open_price,
        }
    except Exception as e:
        logger.error(f"Volume data error for {symbol}: {e}")
        return None

def quick_ai_check(symbol, price, price_change):
    """Enhanced AI check with volume and price momentum analysis"""
    # Get volume data
    vol_data = get_volume_data(symbol)
    
    # Build enhanced prompt with volume and momentum data
    vol_info = ""
    if vol_data:
        vol_info = f"""
Volume Analysis:
- Today volume: {vol_data['volume']:,} shares
- Avg volume (9 days): {vol_data['avg_volume']:,} shares  
- Volume ratio: {vol_data['volume_ratio']}x average {'(HIGH VOLUME - strong signal)' if vol_data['volume_ratio'] > 1.5 else '(normal volume)'}
- 5-day price momentum: {vol_data['momentum_5d']:+.2f}%
- Trading above open price: {vol_data['above_open']}
- Day range: ${vol_data['low']:.2f} - ${vol_data['high']:.2f}"""

    # Get sentiment data
    sentiment = get_sentiment(symbol)
    sentiment_info = ""
    if sentiment:
        sentiment_info = f"""
News Sentiment Analysis:
- Overall sentiment: {sentiment.get('sentiment', 'neutral').upper()}
- Sentiment score: {sentiment.get('score', 0)}/100
- Summary: {sentiment.get('summary', 'No summary')}
- Recent headlines: {'; '.join(sentiment.get('headlines', [])[:2])}"""

    prompt = f"""Precision Alpha AI auto-scanner. Evaluate for paper trade.

Stock: {symbol} | Price: ${price:.2f} | 1-day change: ${price_change:.2f} ({(price_change/max(price,1)*100):.1f}%)
{vol_info}
{sentiment_info}

Key factors to consider:
- High volume (>1.5x average) confirms price moves — stronger signal
- Positive 5-day momentum + high volume = strong buy signal
- Bullish news sentiment increases confidence
- Bearish news sentiment reduces confidence
- Low volume moves are less reliable
- Stock trading above open price is bullish

Respond ONLY with JSON (no markdown), matching this exact shape:
{{"confidence": 65, "volatility": 40, "sync": 70, "side": "buy", "reason": "one sentence including volume and sentiment context"}}
Where confidence, volatility, and sync are numbers 0-100, and side is either "buy" or "sell".
Be very aggressive. confidence>30, volatility<90, sync>30 required."""

    res = requests.post("https://api.anthropic.com/v1/messages",
        headers={"x-api-key": ANTHROPIC_API_KEY, "anthropic-version": "2023-06-01", "Content-Type": "application/json"},
        json={"model": "claude-haiku-4-5-20251001", "max_tokens": 200, "messages": [{"role": "user", "content": prompt}]},
        timeout=20)
    if not res.ok:
        logger.error(f"AI check API error for {symbol}: HTTP {res.status_code} — {res.text[:300]}")
        note_ai_failure(res.status_code, res.text)
        raise ValueError(f"AI check failed: HTTP {res.status_code}")
    body = res.json()
    if 'content' not in body:
        logger.error(f"AI check returned no 'content' for {symbol}: {body}")
        raise ValueError("AI check returned no content")
    text = body['content'][0]['text'].replace('```json','').replace('```','').strip()
    result = json.loads(text)
    note_ai_ok()

    # Volume boost: if volume is 2x+ average and momentum is positive, boost confidence
    if vol_data and vol_data['volume_ratio'] >= 2.0 and vol_data['momentum_5d'] > 0:
        original_conf = result.get('confidence', 0)
        result['confidence'] = min(100, original_conf + 10)
        log_scan(f"📊 {symbol} — volume boost applied ({vol_data['volume_ratio']}x avg vol, conf: {original_conf}→{result['confidence']})")
    
    # Volume penalty: if volume is very low (<0.5x average), reduce confidence
    if vol_data and vol_data['volume_ratio'] < 0.5:
        original_conf = result.get('confidence', 0)
        result['confidence'] = max(0, original_conf - 10)
        log_scan(f"📊 {symbol} — low volume penalty ({vol_data['volume_ratio']}x avg vol, conf: {original_conf}→{result['confidence']})")
    
    # Sentiment boost: bullish news with high score boosts confidence
    if sentiment and sentiment.get('score', 0) >= 50:
        original_conf = result.get('confidence', 0)
        result['confidence'] = min(100, original_conf + 10)
        log_scan(f"📰 {symbol} — bullish sentiment boost (score:{sentiment.get('score')}, conf: {original_conf}→{result['confidence']})")
    
    # Sentiment penalty: bearish news reduces confidence
    elif sentiment and sentiment.get('score', 0) <= -50:
        original_conf = result.get('confidence', 0)
        result['confidence'] = max(0, original_conf - 10)
        log_scan(f"📰 {symbol} — bearish sentiment penalty (score:{sentiment.get('score')}, conf: {original_conf}→{result['confidence']})")
    
    return result, vol_data, sentiment

# ---- Confluence trading system: market regime + multi-signal agreement ----
# Previously auto_scan() traded a stock purely on ONE AI confidence score.
# This replaces that with a confluence approach: several independent
# signals must AGREE before a buy fires, and how many must agree scales
# with the overall market's current trend and volatility (the "regime") —
# calmer, trending-up markets need less confirmation; choppy or declining
# markets need more, and a confirmed downtrend blocks new buys outright.
# This does not change congress_scan(), which is unrelated and untouched.

_regime_cache = {'ts': 0.0, 'regime': None}

def _sma(closes, period):
    if len(closes) < period:
        return None
    return sum(closes[-period:]) / period

def _rsi(closes, period=14):
    """Standard 14-period RSI from a list of closes, oldest to newest."""
    if len(closes) < period + 1:
        return None
    gains, losses = [], []
    for i in range(1, len(closes)):
        change = closes[i] - closes[i - 1]
        gains.append(max(change, 0))
        losses.append(max(-change, 0))
    avg_gain = sum(gains[-period:]) / period
    avg_loss = sum(losses[-period:]) / period
    if avg_loss == 0:
        return 100.0
    rs = avg_gain / avg_loss
    return round(100 - (100 / (1 + rs)), 1)

def get_daily_closes(symbol, days=30):
    """Fetch `days` of daily closes, oldest to newest. Returns [] on failure —
    callers must treat that as 'indicator unavailable', not as zero/neutral.
    Explicitly requests the 'iex' feed: Alpaca's free-tier data plan defaults
    to requiring an explicit feed for some bar queries, and without it some
    requests silently come back empty (200 OK, zero bars) rather than erroring
    — which is exactly what was happening here: every confluence trend/
    momentum signal, and the whole market-regime check, were silently
    unavailable on 2026-10-02 because of this, leaving only sentiment+ai as
    the only two signals ever scored, which trivially passed 2/2 every time."""
    try:
        end = datetime.utcnow().isoformat() + 'Z'
        start = (datetime.utcnow() - timedelta(days=days + 5)).isoformat() + 'Z'  # pad for weekends/holidays
        res = requests.get(
            f"{ALPACA_DATA_URL}/stocks/{symbol}/bars",
            params={'timeframe': '1Day', 'start': start, 'end': end, 'limit': days + 10, 'feed': 'iex'},
            headers=alpaca_hdrs(), timeout=10
        )
        if not res.ok:
            logger.error(f"get_daily_closes HTTP error for {symbol}: {res.status_code} — {res.text[:300]}")
            return []
        bars = res.json().get('bars', [])
        if not bars:
            logger.warning(f"get_daily_closes returned 0 bars for {symbol} (HTTP {res.status_code}, body: {res.text[:200]})")
        return [b['c'] for b in bars]
    except Exception as e:
        logger.error(f"get_daily_closes error for {symbol}: {e}")
        return []

def get_market_regime():
    """SPY's own trend + volatility, defining how strict the confluence bar
    is this scan cycle. Cached for 5 minutes (matches the scan interval) so
    it's computed once per cycle, not once per stock."""
    now = time.time()
    if _regime_cache['regime'] is not None and now - _regime_cache['ts'] < 300:
        return _regime_cache['regime']

    closes = get_daily_closes('SPY', days=30)
    if len(closes) < 21:
        regime = {'trend': 'unknown', 'volatility': 'unknown', 'label': 'Unknown (insufficient SPY data)'}
        _regime_cache['ts'] = now
        _regime_cache['regime'] = regime
        return regime

    sma20 = _sma(closes, 20)
    price = closes[-1]
    trend = 'bull' if price > sma20 else 'bear'

    # Daily % change volatility over the last ~14 days
    recent = closes[-15:]
    pct_changes = [abs((recent[i] - recent[i-1]) / recent[i-1]) for i in range(1, len(recent)) if recent[i-1]]
    avg_daily_move = (sum(pct_changes) / len(pct_changes) * 100) if pct_changes else 0
    if avg_daily_move < 0.7:
        volatility = 'low'
    elif avg_daily_move < 1.5:
        volatility = 'normal'
    else:
        volatility = 'high'

    label = f"{'Bull' if trend=='bull' else 'Bear'}, {volatility.capitalize()} Vol"
    regime = {
        'trend': trend, 'volatility': volatility, 'label': label,
        'spy_price': round(price, 2), 'spy_sma20': round(sma20, 2),
        'avg_daily_move_pct': round(avg_daily_move, 2),
    }
    _regime_cache['ts'] = now
    _regime_cache['regime'] = regime
    return regime

def confluence_threshold_for_regime(regime, symbol=None):
    """How many of the (up to 5) confluence signals must agree, and out of
    how many, given the current regime. Returns (required, out_of) or
    (None, None) if new buys are blocked entirely this regime.
    These specific thresholds are a starting point, not backtested constants
    — tune them once you've watched this run against real market days."""
    if regime['trend'] == 'bear':
        return None, None  # no new buys while SPY is below its own 20-day trend — applies at EVERY risk level
    if regime['trend'] == 'bull' and regime['volatility'] == 'low':
        required, out_of = 3, 5
    elif regime['trend'] == 'bull':  # normal or high vol
        required, out_of = 4, 5
    else:
        required, out_of = 4, 5  # unknown/neutral — be conservative
    # Risk level shifts the bar by +/-1 signal, but never below 2 (one lone
    # signal agreeing is not confluence) and never above the number of
    # signals that exist.
    required = max(2, min(out_of, required + confluence_offset_for(symbol)))
    return required, out_of

def evaluate_confluence(symbol, price, ai_result, vol_data, sentiment):
    """Scores up to 5 independent signals for one stock. Returns
    (signals_agreeing, signals_total, detail_list) — detail_list is for
    logging, so a blocked/allowed decision is always explainable."""
    closes = get_daily_closes(symbol, days=30)
    signals = []

    sma20 = _sma(closes, 20) if closes else None
    if sma20 is not None:
        signals.append(('trend', price > sma20))
    # else: trend signal omitted entirely (not counted for or against) —
    # an unavailable indicator should never silently count as bearish.

    rsi = _rsi(closes) if closes else None
    if rsi is not None:
        signals.append(('momentum', 40 <= rsi <= 70))

    if vol_data and vol_data.get('volume_ratio') is not None:
        signals.append(('volume', vol_data['volume_ratio'] > 1.2))

    if sentiment and sentiment.get('score') is not None:
        signals.append(('sentiment', sentiment['score'] >= 20))

    if ai_result:
        r = rules_for(symbol)
        ai_bullish = (
            ai_result.get('side') == 'buy'
            and ai_result.get('confidence', 0) >= r['minConfidence']
            and ai_result.get('volatility', 100) <= r['maxVolatility']
            and ai_result.get('sync', 0) >= r['minSyncScore']
        )
        signals.append(('ai', ai_bullish))

    agreeing = sum(1 for _, ok in signals if ok)
    return agreeing, len(signals), signals

# ---------------------------------------------------------------------------
# CRASH MODE (PAPER engine only). When the S&P is far below its 20-day average (a real sell-off), the normal rules
# stop all buying. Crash mode instead buys a few sharply oversold, still-healthy large stocks in small pieces, with
# limit orders, and gets out on a bounce, the stops, or a time limit. The live account and customers are not touched.
# Env: CRASH_MODE=0 turns it off. CRASH_SPY_BELOW_PCT (3) how far under the 20-day average counts as a crash;
# CRASH_RSI_MAX (30) how oversold; CRASH_CHUNK (250) dollars per buy; CRASH_MAX_POSITIONS (3);
# CRASH_MAX_HOLD_DAYS (7) calendar days before a crash position is sold regardless.
# ---------------------------------------------------------------------------
CRASH_MODE = os.environ.get("CRASH_MODE", "1").strip() != "0"
CRASH_SPY_BELOW_PCT = _trail_num("CRASH_SPY_BELOW_PCT", 3)
CRASH_RSI_MAX = _trail_num("CRASH_RSI_MAX", 30)
CRASH_CHUNK = _trail_num("CRASH_CHUNK", 250)
CRASH_MAX_POSITIONS = int(_trail_num("CRASH_MAX_POSITIONS", 3))
CRASH_MAX_HOLD_DAYS = _trail_num("CRASH_MAX_HOLD_DAYS", 7)

# Paper-engine minimum hold: an AI SELL signal is ignored until the position is PAPER_MIN_HOLD_DAYS old (default 3
# calendar days; 0 turns it off). Your own track record: positions held over 3 days earned about +$4,000, everything
# shorter lost about $2,500, and the swing backtest agrees a modest hold beats selling early. Stop-loss, profit
# taking, the trailing stop and the crash-mode time limit are never delayed. The live account keeps its own 2-hour hold.
try:
    PAPER_MIN_HOLD_DAYS = max(0.0, float(os.environ.get("PAPER_MIN_HOLD_DAYS", "").strip() or 3))
except Exception:
    PAPER_MIN_HOLD_DAYS = 3.0

def _paper_hold_left_days(symbol):
    """Days still to wait before an AI sell of `symbol` is allowed (0 = allowed). Uses the newer of the engine's own
    last-buy timestamp and Alpaca's fill history, so it also covers positions bought before this rule existed."""
    try:
        if PAPER_MIN_HOLD_DAYS <= 0:
            return 0.0
        t = float(engine_state.get('cooldowns', {}).get(symbol, {}).get('buy') or 0)
        try:
            sync_ledger_from_fills(max_age=60)
            for f in reversed(_fill_cache['fills']):          # newest first
                if f.get('symbol') == symbol and str(f.get('side', '')).lower() == 'buy':
                    ft = datetime.fromisoformat(f['transaction_time'].replace('Z', '+00:00')).timestamp()
                    t = max(t, ft)
                    break
        except Exception:
            pass
        if not t:
            return 0.0
        return max(0.0, PAPER_MIN_HOLD_DAYS - (time.time() - t) / 86400.0)
    except Exception:
        return 0.0

def crash_active(regime):
    """True when SPY is at least CRASH_SPY_BELOW_PCT under its own 20-day average."""
    try:
        if not CRASH_MODE or regime.get('trend') != 'bear':
            return False
        sma, px = float(regime.get('spy_sma20') or 0), float(regime.get('spy_price') or 0)
        return sma > 0 and px > 0 and (sma - px) / sma * 100 >= CRASH_SPY_BELOW_PCT
    except Exception:
        return False

def crash_pick(closes):
    """Pure rule: is this stock a crash-mode dip? Returns the RSI if yes, else None.
    Oversold (RSI under CRASH_RSI_MAX) but not broken: price still above 90% of its 50-day average."""
    if len(closes) < 51:
        return None
    r = _rsi(closes)
    sma50 = _sma(closes, 50)
    if r is None or not sma50:
        return None
    if r < CRASH_RSI_MAX and closes[-1] > sma50 * 0.9:
        return r
    return None

def crash_scan(regime):
    """Places at most ONE crash-mode buy per scan. Returns True if it placed an order."""
    try:
        cs = engine_state.setdefault('crash_state', {})
        pr = requests.get(f"{ALPACA_BASE_URL}/positions", headers=alpaca_hdrs(), timeout=10)
        if not pr.ok:
            return False
        held_syms = {p.get('symbol') for p in pr.json() if float(p.get('qty', 0) or 0) > 0}
        open_crash = [sym for sym in cs if sym in held_syms]
        dist = (float(regime['spy_sma20']) - float(regime['spy_price'])) / float(regime['spy_sma20']) * 100
        log_scan(f"🧯 CRASH MODE on: SPY is {dist:.1f}% under its 20-day average. Looking for oversold large stocks (RSI under {CRASH_RSI_MAX:g}). Crash positions open: {len(open_crash)}/{CRASH_MAX_POSITIONS}")
        if len(open_crash) >= CRASH_MAX_POSITIONS:
            log_scan("🧯 Crash mode: position limit reached, no more crash buys")
            return False
        picks = []
        for sym in MARKET_SCAN_LIST:
            if sym in held_syms:
                continue
            closes = get_daily_closes(sym, days=70)
            r = crash_pick(closes)
            if r is not None:
                picks.append((r, sym))
        picks.sort()
        if not picks:
            log_scan("🧯 Crash mode: nothing oversold enough (and still above its 50-day trend) this scan")
            return False
        for r, sym in picks:
            qr = requests.get(f"{ALPACA_DATA_URL}/stocks/{sym}/trades/latest", headers=alpaca_hdrs(), timeout=10)
            price = qr.json().get('trade', {}).get('p', 0) if qr.ok else 0
            if not price or price < 5:
                continue
            qty = int(CRASH_CHUNK // price)
            if qty < 1:
                log_scan(f"🧯 {sym} @ ${price:.2f} — skipped: 1 share is over the ${CRASH_CHUNK:g} crash-buy size")
                continue
            if cooldown_left(sym, 'sell') > 0 or cooldown_left(sym, 'buy') > 0:
                continue
            exposure = get_exposure(sym)
            if exposure is None or exposure[0] != 0 or exposure[1] != 0:
                continue
            blocked = capital_cap_blocks(price * qty)
            if blocked:
                log_scan(f"🧯 {sym} — trading-account cap: {blocked}")
                continue
            if not is_market_hours():
                return False
            limit = round(price * 1.003, 2)
            or_ = requests.post(f"{ALPACA_BASE_URL}/orders", headers=alpaca_hdrs(),
                json={"symbol": sym, "qty": str(qty), "side": "buy", "type": "limit", "limit_price": str(limit),
                      "time_in_force": "day"}, timeout=10)
            if not or_.ok:
                log_scan(f"❌ {sym} — crash-mode order failed")
                continue
            note_trade(sym, 'buy')
            cs[sym] = {'ts': time.time(), 'entry': price}
            hist = engine_state.setdefault('crash_history', [])
            hist.append({'symbol': sym, 'ts': time.time()})
            del hist[:-300]
            engine_state['weekly_trades'].append({'symbol': sym, 'side': 'buy', 'qty': qty, 'price': price, 'source': 'crash'})
            entry = f"{datetime.now(pytz.timezone('America/New_York')).strftime('%I:%M %p')} · CRASH-MODE BUY: {qty} {sym} @ ${price:.2f} (limit ${limit:.2f}) · RSI {r}, oversold while the S&P is {dist:.1f}% under its 20-day average"
            engine_state['trade_log'].insert(0, entry)
            engine_state['trade_log'] = engine_state['trade_log'][:50]
            log_customer(f"🧯 Crash mode bought {qty} {sym}: it's sharply oversold (RSI {r}) but still above its 50-day trend. It sells on a bounce, the stop-loss, or after {CRASH_MAX_HOLD_DAYS:g} days.")
            save_state()
            log_scan(f"🚀 ORDER PLACED (CRASH MODE): BUY {qty} {sym} @ ${price:.2f}, limit ${limit:.2f}")
            return True
        return False
    except Exception as e:
        log_scan(f"⚠️ Crash mode error: {type(e).__name__}: {str(e)[:80]}")
        return False

# ---------------------------------------------------------------------------
# CRASH HEDGE: SPY PUT (PAPER engine only). When crash mode is active the engine buys ONE put on SPY (a bet that
# the market keeps falling; the most you can lose is what you pay). Chosen: expiry about HEDGE_DTE (35) days out,
# strike about 1.5% under the SPY price, at most HEDGE_MAX_COST dollars per contract, tight bid/ask only.
# Exits (checked every scan): +HEDGE_TP_PCT% gain (60), -HEDGE_STOP_PCT% loss (50), 7 days before expiry,
# or when the crash is over (SPY back above its 20-day average). One hedge at a time; HEDGE_COOLDOWN_DAYS (5)
# between buys. Env: HEDGE_PUTS=0 turns it off. Live account and customers are never touched.
# ---------------------------------------------------------------------------
HEDGE_PUTS = os.environ.get("HEDGE_PUTS", "1").strip() != "0"
HEDGE_DTE = _trail_num("HEDGE_DTE", 35)
HEDGE_MAX_COST = _trail_num("HEDGE_MAX_COST", 400)
HEDGE_TP_PCT = _trail_num("HEDGE_TP_PCT", 60)
HEDGE_STOP_PCT = _trail_num("HEDGE_STOP_PCT", 50)
HEDGE_COOLDOWN_DAYS = _trail_num("HEDGE_COOLDOWN_DAYS", 5)

def _occ_expiry(sym):
    try:
        return datetime.strptime(sym[-15:-9], "%y%m%d").date()
    except Exception:
        return None

def _opt_quote(sym):
    """(bid, ask) for one option contract, or (None, None)."""
    try:
        r = requests.get(f"{ALPACA_OPTIONS_DATA_URL}/options/snapshots", headers=alpaca_hdrs(), params={'symbols': sym}, timeout=10)
        q = (r.json().get('snapshots', {}).get(sym) or {}).get('latestQuote') or {} if r.ok else {}
        bp, ap = q.get('bp'), q.get('ap')
        return (float(bp) if bp else None), (float(ap) if ap else None)
    except Exception:
        return None, None

def hedge_pick(spy_price, contracts, today):
    """Pure rule: from Alpaca contract dicts choose the put nearest HEDGE_DTE days out whose strike is nearest
    1.5% under the SPY price. Returns the contract symbol or None."""
    best, best_key = None, None
    for c in contracts:
        try:
            if str(c.get('type', '')).lower() != 'put' or c.get('tradable') is False:
                continue
            exp = datetime.strptime(str(c['expiration_date'])[:10], "%Y-%m-%d").date()
            dte = (exp - today).days
            if dte < 21 or dte > 60:
                continue
            k = abs(float(c['strike_price']) - spy_price * 0.985)
            key = (abs(dte - HEDGE_DTE) // 7, k)
            if best_key is None or key < best_key:
                best, best_key = c['symbol'], key
        except Exception:
            continue
    return best

def hedge_manage(regime=None):
    """Exit rules for open SPY put hedges. Returns number of sells placed."""
    n = 0
    try:
        res = requests.get(f"{ALPACA_BASE_URL}/positions", headers=alpaca_hdrs(), timeout=10)
        if not res.ok:
            return 0
        crash_over = False
        try:
            reg = regime or get_market_regime()
            crash_over = reg.get('trend') == 'bull' or (reg.get('spy_price') and reg.get('spy_sma20') and float(reg['spy_price']) >= float(reg['spy_sma20']))
        except Exception:
            pass
        today = datetime.now(pytz.timezone('America/New_York')).date()
        for pos in res.json():
            sym = pos.get('symbol') or ''
            if not _OCC_RE.match(sym) or sym[-9] != 'P' or float(pos.get('qty', 0) or 0) <= 0:
                continue
            entry, cur = float(pos.get('avg_entry_price', 0) or 0), float(pos.get('current_price', 0) or 0)
            if entry <= 0:
                continue
            pct = (cur - entry) / entry * 100
            exp = _occ_expiry(sym)
            why = None
            if pct >= HEDGE_TP_PCT:
                why = f"take profit: put is up {pct:.0f}%"
            elif pct <= -HEDGE_STOP_PCT:
                why = f"stop: put is down {pct:.0f}%"
            elif exp and (exp - today).days <= 7:
                why = "expires within 7 days"
            elif crash_over:
                why = "the sell-off is over (SPY back above its 20-day average)"
            if not why or not is_market_hours():
                continue
            bid, ask = _opt_quote(sym)
            limit = round(bid if bid else cur * 0.97, 2)
            qty = int(float(pos.get('qty')))
            o = requests.post(f"{ALPACA_BASE_URL}/orders", headers=alpaca_hdrs(),
                json={"symbol": sym, "qty": str(qty), "side": "sell", "type": "limit", "limit_price": str(max(limit, 0.01)), "time_in_force": "day"}, timeout=10)
            if o.ok:
                n += 1
                pl = (cur - entry) * 100 * qty
                entry_txt = f"{datetime.now(pytz.timezone('America/New_York')).strftime('%I:%M %p')} · HEDGE SELL: {qty}x {sym} (limit ${limit:.2f}) · {why} · about ${pl:+.0f}"
                engine_state['trade_log'].insert(0, entry_txt)
                engine_state['trade_log'] = engine_state['trade_log'][:50]
                log_scan(f"🛡️ Sold SPY put hedge {sym}: {why}")
                log_customer(f"🛡️ Closed the SPY put hedge: {why}.")
                save_state()
            else:
                log_scan(f"❌ Hedge sell failed for {sym}: {o.text[:80]}")
    except Exception as e:
        log_scan(f"⚠️ Hedge manage error: {type(e).__name__}: {str(e)[:80]}")
    return n

def hedge_scan(regime):
    """During crash mode, buy one SPY put if none is open and none was bought in the last HEDGE_COOLDOWN_DAYS."""
    try:
        if not HEDGE_PUTS or not is_market_hours():
            return False
        hs = engine_state.setdefault('hedge_state', {})
        if time.time() - float(hs.get('last_buy') or 0) < HEDGE_COOLDOWN_DAYS * 86400:
            return False
        pr = requests.get(f"{ALPACA_BASE_URL}/positions", headers=alpaca_hdrs(), timeout=10)
        if not pr.ok:
            return False
        if any(_OCC_RE.match(p.get('symbol') or '') and (p.get('symbol') or '')[-9] == 'P' for p in pr.json()):
            return False
        spy = float(regime.get('spy_price') or 0)
        if spy <= 0:
            return False
        today = datetime.now(pytz.timezone('America/New_York')).date()
        cr = requests.get(f"{ALPACA_BASE_URL}/options/contracts", headers=alpaca_hdrs(), timeout=15, params={
            'underlying_symbols': 'SPY', 'type': 'put', 'status': 'active', 'limit': 1000,
            'expiration_date_gte': (today + timedelta(days=21)).isoformat(), 'expiration_date_lte': (today + timedelta(days=60)).isoformat(),
            'strike_price_gte': round(spy * 0.95), 'strike_price_lte': round(spy)})
        if not cr.ok:
            log_scan(f"🛡️ Hedge: could not load SPY put contracts (HTTP {cr.status_code}). Options may not be enabled on this account.")
            return False
        sym = hedge_pick(spy, cr.json().get('option_contracts', []), today)
        if not sym:
            log_scan("🛡️ Hedge: no suitable SPY put found this scan")
            return False
        bid, ask = _opt_quote(sym)
        if not bid or not ask or ask <= 0:
            log_scan(f"🛡️ Hedge: no live quote for {sym}, skipping")
            return False
        mid = (bid + ask) / 2
        if (ask - bid) / mid > 0.15:
            log_scan(f"🛡️ Hedge: {sym} bid/ask too wide (${bid:.2f}/${ask:.2f}), skipping")
            return False
        cost = ask * 100
        if cost > HEDGE_MAX_COST:
            log_scan(f"🛡️ Hedge: {sym} costs ${cost:.0f} per contract, over the ${HEDGE_MAX_COST:g} limit, skipping")
            return False
        blocked = capital_cap_blocks(cost)
        if blocked:
            log_scan(f"🛡️ Hedge — trading-account cap: {blocked}")
            return False
        o = requests.post(f"{ALPACA_BASE_URL}/orders", headers=alpaca_hdrs(), timeout=10,
            json={"symbol": sym, "qty": "1", "side": "buy", "type": "limit", "limit_price": str(round(ask, 2)), "time_in_force": "day"})
        if not o.ok:
            log_scan(f"❌ Hedge order failed: {o.text[:100]}")
            return False
        hs['last_buy'] = time.time()
        entry = f"{datetime.now(pytz.timezone('America/New_York')).strftime('%I:%M %p')} · HEDGE BUY: 1x {sym} @ ${ask:.2f} (cost ${cost:.0f}) · SPY put while the S&P is in a sell-off"
        engine_state['trade_log'].insert(0, entry)
        engine_state['trade_log'] = engine_state['trade_log'][:50]
        log_customer(f"🛡️ Crash hedge: bought 1 SPY put (cost about ${cost:.0f}, the most it can lose). It gains if the market keeps falling.")
        log_scan(f"🚀 ORDER PLACED (HEDGE): BUY 1x {sym} @ ${ask:.2f}")
        save_state()
        return True
    except Exception as e:
        log_scan(f"⚠️ Hedge error: {type(e).__name__}: {str(e)[:80]}")
        return False

# ---------------------------------------------------------------------------
# COVERED CALLS / BUY-WRITE (PAPER engine only). A covered call needs 100 shares, and the normal engine never holds
# that many, so this is its own small program: buy 100 shares of ONE cheap, liquid ETF (CC_SYMBOLS), then sell one
# call about 30 days out and about 3% above the price. You keep the premium; if the price ends above the strike the
# shares are sold at that strike (you give up gains above it). The risk is the shares falling (premium only cushions).
# Rules: only when the market is not in a downtrend; the call must pay at least CC_MIN_PREMIUM_PCT (0.6) of the
# share price with a tight bid/ask; one program at a time; shares cost at most CC_MAX_COST ($6,000).
# Exits: buy the call back when 75% of the premium is earned, or if the shares fall by the stop-loss % (then the
# normal stop sells the shares on the next scan). Env: COVERED_CALLS=0 turns it off.
# ---------------------------------------------------------------------------
COVERED_CALLS = os.environ.get("COVERED_CALLS", "1").strip() != "0"
CC_SYMBOLS = [x.strip().upper() for x in (os.environ.get("CC_SYMBOLS", "").strip() or "XLF,XLU,XLE,KRE,EEM").split(",") if x.strip()]
CC_MAX_COST = _trail_num("CC_MAX_COST", 6000)
CC_MIN_PREMIUM_PCT = _trail_num("CC_MIN_PREMIUM_PCT", 0.6)
CC_TAKE_PCT = _trail_num("CC_TAKE_PCT", 75)

def cc_pick_call(price, contracts, today):
    """Pure rule: the call nearest 30 days out whose strike is nearest 3% above the price (never under 2% above)."""
    best, best_key = None, None
    for c in contracts:
        try:
            if str(c.get('type', '')).lower() != 'call' or c.get('tradable') is False:
                continue
            dte = (datetime.strptime(str(c['expiration_date'])[:10], "%Y-%m-%d").date() - today).days
            k = float(c['strike_price'])
            if dte < 21 or dte > 45 or k < price * 1.02:
                continue
            key = (abs(dte - 30) // 7, abs(k - price * 1.03))
            if best_key is None or key < best_key:
                best, best_key = c['symbol'], key
        except Exception:
            continue
    return best

def _cc_contracts(root, price, today):
    r = requests.get(f"{ALPACA_BASE_URL}/options/contracts", headers=alpaca_hdrs(), timeout=15, params={
        'underlying_symbols': root, 'type': 'call', 'status': 'active', 'limit': 1000,
        'expiration_date_gte': (today + timedelta(days=21)).isoformat(), 'expiration_date_lte': (today + timedelta(days=45)).isoformat(),
        'strike_price_gte': round(price * 1.02, 2), 'strike_price_lte': round(price * 1.08, 2)})
    return r.json().get('option_contracts', []) if r.ok else []

def cc_run(regime):
    """One pass of the covered-call program. Returns a short status string (for tests)."""
    if not COVERED_CALLS or not is_market_hours():
        return "off"
    try:
        today = datetime.now(pytz.timezone('America/New_York')).date()
        pr = requests.get(f"{ALPACA_BASE_URL}/positions", headers=alpaca_hdrs(), timeout=10)
        if not pr.ok:
            return "no positions"
        shares, shorts = {}, {}
        for p in pr.json():
            sym, q = p.get('symbol') or '', float(p.get('qty', 0) or 0)
            if _OCC_RE.match(sym):
                if sym[-9] == 'C' and q < 0:
                    shorts[sym[:-15]] = p
            elif sym in CC_SYMBOLS and q > 0:
                shares[sym] = p
        cs = engine_state.setdefault('cc_state', {})
        # 1) manage short calls
        for root, p in shorts.items():
            sym = p['symbol']
            credit, cur = float(p.get('avg_entry_price', 0) or 0), float(p.get('current_price', 0) or 0)
            sh = shares.get(root)
            why = None
            if credit > 0 and cur <= credit * (1 - CC_TAKE_PCT / 100.0):
                why = f"{CC_TAKE_PCT:g}% of the premium is earned"
            elif sh and float(sh.get('avg_entry_price', 0) or 0) > 0:
                loss = (float(sh['current_price']) - float(sh['avg_entry_price'])) / float(sh['avg_entry_price']) * 100
                if loss <= -RULES['maxLossPct']:
                    why = f"the shares are down {loss:.1f}% (stop-loss); closing the call so the shares can be sold"
            if why:
                bid, ask = _opt_quote(sym)
                lim = round(ask if ask else cur * 1.05, 2)
                o = requests.post(f"{ALPACA_BASE_URL}/orders", headers=alpaca_hdrs(), timeout=10,
                    json={"symbol": sym, "qty": str(int(abs(float(p['qty'])))), "side": "buy", "type": "limit", "limit_price": str(max(lim, 0.01)), "time_in_force": "day"})
                if o.ok:
                    cs['last_close'] = time.time()
                    log_scan(f"🧾 Covered call {sym} bought back: {why}")
                    log_customer(f"🧾 Closed the covered call on {root}: {why}.")
                    engine_state['trade_log'].insert(0, f"{datetime.now(pytz.timezone('America/New_York')).strftime('%I:%M %p')} · CALL BUY-BACK: {sym} (limit ${lim:.2f}) · {why}")
                    engine_state['trade_log'] = engine_state['trade_log'][:50]
                    save_state()
                return "managed"
        if shorts:
            return "call open"
        # 2) have 100+ shares, no call yet: sell one
        for root, p in shares.items():
            if float(p['qty']) >= 100:
                price = float(p.get('current_price', 0) or 0)
                sym = cc_pick_call(price, _cc_contracts(root, price, today), today)
                bid, ask = _opt_quote(sym) if sym else (None, None)
                if not sym or not bid or not ask or (ask - bid) / ((ask + bid) / 2) > 0.15 or bid / price * 100 < CC_MIN_PREMIUM_PCT:
                    log_scan(f"🧾 Covered call: {root} shares held, but no call pays enough with a tight bid/ask right now")
                    return "waiting for a good call"
                lim = round((bid + ask) / 2, 2)
                o = requests.post(f"{ALPACA_BASE_URL}/orders", headers=alpaca_hdrs(), timeout=10,
                    json={"symbol": sym, "qty": "1", "side": "sell", "type": "limit", "limit_price": str(lim), "time_in_force": "day"})
                if o.ok:
                    log_scan(f"🚀 ORDER PLACED (COVERED CALL): SELL 1x {sym} @ ${lim:.2f} against 100 {root}")
                    log_customer(f"🧾 Sold a covered call on {root} for about ${lim * 100:.0f}. If {root} ends above the strike the shares are sold there.")
                    engine_state['trade_log'].insert(0, f"{datetime.now(pytz.timezone('America/New_York')).strftime('%I:%M %p')} · COVERED CALL: sold 1x {sym} @ ${lim:.2f} (premium ${lim * 100:.0f}) against 100 {root}")
                    engine_state['trade_log'] = engine_state['trade_log'][:50]
                    save_state()
                    return "sold call"
                log_scan(f"❌ Covered call order failed: {o.text[:100]}")
                return "order failed"
        if shares:
            if time.time() - float(cs.get('bought') or 0) < 86400:
                return "waiting for shares to fill"
            return "leftover shares (under 100) are managed by the normal rules"
        # 3) nothing running: maybe start one (buy 100 shares of the first symbol with a good call)
        if regime.get('trend') == 'bear' or _paper_buy_cutoff_passed():
            return "not now"
        if time.time() - float(cs.get('last_close') or 0) < 86400:
            return "cooling down"
        for root in CC_SYMBOLS:
            qr = requests.get(f"{ALPACA_DATA_URL}/stocks/{root}/trades/latest", headers=alpaca_hdrs(), timeout=10)
            price = qr.json().get('trade', {}).get('p', 0) if qr.ok else 0
            if not price or price * 100 > CC_MAX_COST:
                continue
            sym = cc_pick_call(price, _cc_contracts(root, price, today), today)
            bid, ask = _opt_quote(sym) if sym else (None, None)
            if not sym or not bid or not ask or (ask - bid) / ((ask + bid) / 2) > 0.15 or bid / price * 100 < CC_MIN_PREMIUM_PCT:
                continue
            if capital_cap_blocks(price * 100):
                log_scan(f"🧾 Covered call: trading-account cap blocks buying 100 {root}")
                return "capped"
            lim = round(price * 1.002, 2)
            o = requests.post(f"{ALPACA_BASE_URL}/orders", headers=alpaca_hdrs(), timeout=10,
                json={"symbol": root, "qty": "100", "side": "buy", "type": "limit", "limit_price": str(lim), "time_in_force": "day"})
            if o.ok:
                note_trade(root, 'buy')
                cs['bought'] = time.time()
                log_scan(f"🚀 ORDER PLACED (COVERED-CALL SHARES): BUY 100 {root} @ ${price:.2f}; the call is sold once the shares fill (next scan)")
                log_customer(f"🧾 Covered-call program: bought 100 {root} (about ${price * 100:.0f}). Next scan sells a call against them.")
                engine_state['trade_log'].insert(0, f"{datetime.now(pytz.timezone('America/New_York')).strftime('%I:%M %p')} · COVERED-CALL SHARES: BUY 100 {root} @ ${price:.2f} (limit ${lim:.2f})")
                engine_state['trade_log'] = engine_state['trade_log'][:50]
                save_state()
                return "bought shares"
            log_scan(f"❌ Covered-call share order failed: {o.text[:100]}")
            return "order failed"
        log_scan("🧾 Covered call: no ETF on the list has a call that pays enough right now")
        return "no candidate"
    except Exception as e:
        log_scan(f"⚠️ Covered call error: {type(e).__name__}: {str(e)[:80]}")
        return "error"

def auto_scan():
    reset_if_needed()
    sweep_vault_if_due()
    _record_rule_version()
    if not is_market_hours():
        log_scan("⏰ Outside trading hours — scan skipped"); return
    _sample_exposure()

    # ALWAYS check and sell positions first — even if daily loss limit hit
    check_and_sell_positions()

    real_pl = get_real_today_pl()
    engine_state['today_pl'] = real_pl
    if real_pl <= -RULES['maxDailyLoss']:
        log_scan(f"🔴 Daily loss limit hit (P&L: ${real_pl:.2f}) — no new buys"); return

    if RULES['maxTrades'] < 999 and len(engine_state['weekly_trades']) >= RULES['maxTrades']:
        log_scan(f"🔴 Weekly trade limit reached ({len(engine_state['weekly_trades'])}/{int(RULES['maxTrades'])}) — no new buys"); return

    no_buy_now = _paper_buy_cutoff_passed()
    if no_buy_now:
        log_scan(f"🕛 After {_cutoff_label(PAPER_NO_BUY_AFTER_MIN)} ET — no new buys (sells, stop-losses and profit-taking still run)")

    market_regime = get_market_regime()
    log_scan(f"📊 Market regime: {market_regime['label']}" + (
        f" (SPY ${market_regime['spy_price']} vs 20d SMA ${market_regime['spy_sma20']})"
        if market_regime.get('spy_price') else ""
    ))

    hedge_manage(market_regime)
    cc_run(market_regime)
    if crash_active(market_regime) and not no_buy_now:
        crash_scan(market_regime)
        hedge_scan(market_regime)

    log_scan(f"🔍 Scanning {len(MARKET_SCAN_LIST)} stocks...")
    for symbol in MARKET_SCAN_LIST:
        try:
            qr = requests.get(f"{ALPACA_DATA_URL}/stocks/{symbol}/trades/latest", headers=alpaca_hdrs(), timeout=10)
            if not qr.ok:
                _why_set(symbol, 'skip', "Couldn't get a price for it this scan."); continue
            price = qr.json().get('trade', {}).get('p', 0)
            if not price or price < 5 or price > 500:
                _why_set(symbol, 'skip', ("Price is $%.2f, outside the $5 to $500 range the engine trades." % price) if price else "No price available this scan."); continue

            end = datetime.utcnow().isoformat() + 'Z'
            start = (datetime.utcnow() - timedelta(days=3)).isoformat() + 'Z'
            br = requests.get(f"{ALPACA_DATA_URL}/stocks/{symbol}/bars?timeframe=1Day&start={start}&end={end}&limit=5", headers=alpaca_hdrs(), timeout=10)
            price_change = 0
            day_open = None  # today's opening price, for the per-stock loss rule
            if br.ok:
                bars = br.json().get('bars', [])
                if len(bars) >= 2: price_change = bars[-1]['c'] - bars[-2]['c']
                today_et = datetime.now(pytz.timezone('America/New_York')).strftime('%Y-%m-%d')
                if bars and str(bars[-1].get('t', ''))[:10] == today_et:
                    day_open = bars[-1].get('o')

            try:
                ai, vol_data, sentiment = quick_ai_check(symbol, price, price_change)
            except Exception:
                _why_set(symbol, 'skip', "The AI check didn't return an answer this scan."); continue

            conf, vol, sync = ai.get('confidence',0), ai.get('volatility',100), ai.get('sync',0)
            side, reason = ai.get('side','buy'), ai.get('reason','')

            r = rules_for(symbol)
            if conf < r['minConfidence'] or vol > r['maxVolatility'] or sync < r['minSyncScore']:
                log_scan(f"⚫ {symbol} — blocked (C:{conf} V:{vol} S:{sync})"); continue

            # Ideas feed (paper only): a buy signal that the engine will NOT take on its own
            # (market gate closed, too few signals, or past the cutoff) is offered to the
            # person as an idea they can approve. Never places an order here.
            if side == 'buy':
                try:
                    idea_consider(symbol, price, ai, vol_data, sentiment, market_regime, no_buy_now)
                except Exception as _ie:
                    logger.warning(f"idea_consider {symbol}: {_ie}")

            # Confluence gate: only applies to NEW BUYS. A sell signal is
            # risk-REDUCING (closing exposure you already hold), so it isn't
            # held to the same bar as opening a new position — it still has
            # to clear the basic AI-quality check above, plus the "did we
            # actually hold shares" check below.
            if side == 'buy' and no_buy_now:
                _why_set(symbol, 'skip', f"No new buys after {_cutoff_label(PAPER_NO_BUY_AFTER_MIN)} ET. The engine only buys in the morning and early afternoon, because later buys have lost money on average.")
                continue
            if side == 'buy':
                required, out_of = confluence_threshold_for_regime(market_regime, symbol)
                if required is None:
                    log_scan(f"⛔ {symbol} — buy signal ignored: market regime is {market_regime['label']}, new buys paused")
                    log_customer(explain_regime_blocked(symbol, market_regime['label']))
                    continue
                agreeing, total, detail = evaluate_confluence(symbol, price, ai, vol_data, sentiment)
                if total == 0:
                    log_scan(f"⏭ {symbol} — no confluence signals available, skipping"); continue
                # Threshold is defined against a target denominator (out_of),
                # scaled down if fewer signals were actually available this run
                # (e.g. trend omitted for a newly-listed stock with thin history).
                effective_required = min(required, total)
                if agreeing < effective_required:
                    detail_str = ', '.join(f"{name}:{'✓' if ok else '✗'}" for name, ok in detail)
                    log_scan(f"⚫ {symbol} — confluence {agreeing}/{total} (need {effective_required}) [{detail_str}]")
                    log_customer(explain_confluence_block(symbol, agreeing, total, effective_required, market_regime['label']))
                    continue
                detail_str = ', '.join(f"{name}:{'✓' if ok else '✗'}" for name, ok in detail)
                log_scan(f"✅ {symbol} — confluence {agreeing}/{total} agree [{detail_str}]")
                # Customer-facing entry logged below once we know new-vs-scaling-in,
                # so it's not duplicated here — see action_label a few lines down.

            # Position/exposure check. Counts pending (unfilled) orders, and never
            # opens shorts: this app only buys, and sells only shares it holds.
            exposure = get_exposure(symbol)
            if exposure is None:
                log_scan(f"⏭ {symbol} — couldn't verify position/open orders, skipping"); continue
            held, pending_buy, pending_sell = exposure

            if side == 'sell':
                sellable = held - pending_sell
                if sellable <= 0:
                    log_scan(f"⏭ {symbol} — SELL signal but no long shares to sell (shorting disabled), skipping")
                    continue
                if symbol in engine_state.get('crash_state', {}):
                    log_scan(f"🧯 {symbol} — AI sell signal ignored: it's a crash-mode position (exits: bounce target, stops, or the time limit)")
                    continue
                hold_left = _paper_hold_left_days(symbol)
                if hold_left > 0:
                    log_scan(f"⏳ {symbol} — SELL signal ignored: minimum hold of {PAPER_MIN_HOLD_DAYS:g} days, {hold_left:.1f} to go (stop-loss, profit-taking and trailing stop still active)")
                    continue
                left = cooldown_left(symbol, 'buy')
                if left > 0:
                    log_scan(f"⏳ {symbol} — SELL signal ignored: bought it recently, cooldown {left:.0f} more min (stop-loss still active)")
                    continue
                # Same-direction spacing: after ANY sell of this stock (AI sell, stop or
                # profit-taking), wait out the cooldown before another AI sell of it.
                left = cooldown_left(symbol, 'sell')
                if left > 0:
                    log_scan(f"⏳ {symbol} — SELL signal ignored: sold it recently, cooldown {left:.0f} more min (stop-loss still active)")
                    continue
                current_qty = held
            else:
                current_qty = max(held, 0) + pending_buy  # effective exposure incl. queued orders
                if held < 0:
                    log_scan(f"⏭ {symbol} — short position open ({held}), skipping buys until it's covered")
                    continue
                if current_qty >= r['maxSharesPerStock']:
                    log_scan(f"⏭ {symbol} — max {r['maxSharesPerStock']} shares held/pending, skipping{level_tag(symbol)}")
                    continue
                left = cooldown_left(symbol, 'sell')
                if left > 0:
                    log_scan(f"⏳ {symbol} — BUY signal ignored: sold it recently, cooldown {left:.0f} more min")
                    continue
                # Same-direction spacing: after buying this stock, wait out the cooldown
                # before adding another share of it (no stacking within minutes).
                left = cooldown_left(symbol, 'buy')
                if left > 0:
                    log_scan(f"⏳ {symbol} — BUY signal ignored: bought it recently, cooldown {left:.0f} more min")
                    continue
                # Per-stock daily loss: this ONE stock is down too much today,
                # so no more buys of it until tomorrow. Other stocks carry on.
                stock_limit = r.get('maxDailyLossPerStock') or 0
                if stock_limit > 0:
                    stock_pl = stock_today_pl(symbol, held, price, day_open)
                    if stock_pl is not None and stock_pl <= -stock_limit:
                        log_scan(f"🔻 {symbol} — down ${-stock_pl:.2f} today (per-stock limit ${stock_limit:.0f}), no more buys of it today{level_tag(symbol)}")
                        log_customer(f"🔻 {symbol} — Paused for today. It's down ${-stock_pl:.2f} on its own, past your ${stock_limit:.0f} per-stock limit. Other stocks keep trading.")
                        continue

            # A full scan takes ~90 seconds, so the 4:00 PM close can pass while a
            # scan is running. Re-check right before ordering (cached clock) so an
            # order is never queued overnight for the next open.
            if not is_market_hours():
                log_scan(f"⏰ {symbol} — market closed during this scan, not placing the order")
                break

            qty = 1  # Always buy 1 share at a time
            # A buy on a symbol already holding shares IS scaling in — it's
            # only allowed to reach here because the SAME confluence bar that
            # gates a brand-new position agreed again on this later scan (see
            # the confluence gate above, which applies uniformly to every
            # buy regardless of current_qty). maxSharesPerStock is the
            # ultimate cap on how far scaling in can go — no separate
            # "max adds per day" counter, since that cap already bounds it.
            is_scale_in = side == 'buy' and current_qty > 0
            action_label = 'SCALING IN' if is_scale_in else ('NEW POSITION' if side == 'buy' else 'SELL')
            log_scan(f"✅ {symbol} — {side.upper()} signal ({action_label}). Placing... (holding {current_qty}/{r['maxSharesPerStock']}){level_tag(symbol)}")

            if side == 'buy':
                blocked = capital_cap_blocks(price)
                if blocked:
                    log_scan(f"⛔ {symbol} — trading-account cap: {blocked}")
                    log_customer(f"⛔ {symbol} — Skipped. Buying more would put more money at risk than your trading account holds.")
                    continue
                gblocked = gap_guard_blocks(symbol, price, current_qty)
                if gblocked:
                    log_scan(f"🌙 {symbol} — overnight-gap guard: {gblocked}")
                    continue
            sell_entry = get_avg_entry(symbol) if side == 'sell' else None  # must read BEFORE the sell closes the position
            or_ = requests.post(f"{ALPACA_BASE_URL}/orders", headers=alpaca_hdrs(),
                json={"symbol": symbol, "qty": str(qty), "side": side, "type": "market", "time_in_force": "day"}, timeout=10)
            if not or_.ok:
                log_scan(f"❌ {symbol} — order failed"); continue
            note_trade(symbol, side)
            if side == 'sell' and sell_entry:
                record_realized(symbol, qty, sell_entry, price, "AI sell signal", 'ai')

            engine_state['weekly_trades'].append({'symbol': symbol, 'side': side, 'qty': qty, 'price': price, 'source': 'auto'})
            entry = f"{datetime.now(pytz.timezone('America/New_York')).strftime('%I:%M %p')} · AUTO {action_label}: {side.upper()} {qty} {symbol} @ ${price:.2f} · {reason}"
            engine_state['trade_log'].insert(0, entry)
            engine_state['trade_log'] = engine_state['trade_log'][:50]
            if side == 'buy':
                log_customer(explain_confluence_pass(symbol, agreeing, total, action_label, market_regime['label']))
            else:
                log_customer(explain_sell_signal(symbol, qty))
            save_state()
            log_scan(f"🚀 ORDER PLACED ({action_label}): {side.upper()} {qty} {symbol} @ ${price:.2f}")
            # No per-trade email — see check_and_send_weekly_email().
            break
        except Exception as e:
            log_scan(f"⚫ {symbol} — {str(e)[:40]}"); continue
        time.sleep(0.5)
    log_scan("✓ Scan complete — next in 5 min")

def engine_loop():
    while engine_state['running']:
        try:
            auto_scan()
            engine_state['last_scan_done'] = time.time()      # a scan that ran to the end (health page watches this)
        except Exception as e:
            logger.error(f"Engine error: {e}")
            # Also surface it on the dashboard feed — previously a crashing scan
            # was visible only in the server logs and looked like silence here.
            log_scan(f"⚠️ Scan crashed: {type(e).__name__}: {str(e)[:120]} — retrying in 5 min")
        time.sleep(300)

def weekly_email_loop():
    """Runs independently of the trading engines' on/off state, so the
    Saturday summary still gets checked and sent even if you've stopped
    Auto/Congress engines that day. Checks every 30 minutes — cheap, and
    check_and_send_weekly_email() itself no-ops on any day but Saturday, and
    again after it's already sent once that week."""
    while True:
        try: check_and_send_weekly_email()
        except Exception as e: logger.error(f"Weekly email check error: {e}")
        time.sleep(1800)

# ---- Congress data: poll every source in parallel, use the best one ----
# Sources race side by side (total wait = the slowest one, capped), but the
# winner is picked on DATA QUALITY, not speed: the scan runs once a day, so a
# fresher, fuller dataset matters far more than a faster response. Every
# source's result is logged and kept in congress_state['last_race'] so you can
# see which ones are alive and how they compare.
CONGRESS_SOURCES = [
    {'name': 'House Stock Watcher (S3)', 'kind': 'legacy',
     'url': "https://house-stock-watcher-data.s3-us-east-2.amazonaws.com/data/all_transactions.json"},
    {'name': 'GitHub trades.json', 'kind': 'legacy',
     'url': "https://raw.githubusercontent.com/ratemycongress/congressional-stock-trades/main/data/trades.json"},
    # House + Senate STOCK Act filings, newest transaction first, last 3 months.
    # Keyless use is capped (30 requests/day per IP — Render IPs are shared, so
    # set BARGO_API_KEY on Render for a reliable limit). Terms require a visible
    # credit linking to Bargo wherever the data is DISPLAYED to users.
    {'name': 'Bargo API (House+Senate)', 'kind': 'bargo',
     'url': "https://www.bargo.ai/free-apis/congress/v1/trades?limit=100"},
    # Disclosed Capitol: free tier = last 90 days. Needs a free key in the
    # DISCLOSED_CAPITOL_KEY environment variable on Render (sent as DC-API-Key).
    # Their docs don't show this feed's exact field names, so the parser below
    # tries several likely ones, and 'sample' in last_race shows the raw first row.
    {'name': 'Disclosed Capitol', 'kind': 'dcapitol',
     'url': "https://api.disclosedcapitol.com/trades/recent?limit=100"},
]

def _parse_date(s):
    """Best-effort 'YYYY-MM-DD' from ISO or MM/DD/YYYY; '' if unparseable."""
    if not s:
        return ''
    s = str(s).strip()[:10]
    for fmt in ('%Y-%m-%d', '%m/%d/%Y'):
        try:
            return datetime.strptime(s, fmt).strftime('%Y-%m-%d')
        except ValueError:
            continue
    return ''

def _action_from_type(tx):
    t = str(tx or '').lower()
    if 'exchange' in t:
        return None
    if 'purchase' in t or 'buy' in t:
        return 'buy'
    if 'sale' in t or 'sell' in t:
        return 'sell'
    return None  # unknown type: skip rather than guess a direction

def _pick_ticker(item):
    """Ticker from whichever field a source uses (some nest it under 'asset')."""
    for k in ('ticker', 'symbol', 'stock_ticker', 'asset_ticker'):
        v = item.get(k)
        if v:
            return str(v).strip().upper()
    a = item.get('asset')
    if isinstance(a, dict):
        for k in ('ticker', 'symbol'):
            if a.get(k):
                return str(a[k]).strip().upper()
    return ''

def _normalize_congress_rows(rows):
    out = []
    for item in rows:
        if not isinstance(item, dict):
            continue
        ticker = _pick_ticker(item)
        if not ticker or ticker in ('--', 'N/A') or len(ticker) > 5:
            continue
        action = _action_from_type(item.get('type') or item.get('transaction_type') or item.get('trade_type'))
        if not action:
            continue
        date = max(_parse_date(item.get('transaction_date')), _parse_date(item.get('disclosure_date')))
        out.append({'ticker': ticker, 'action': action, 'date': date})
    # Newest first. If no row has a date this is a no-op (stable sort), which
    # preserves the old "first 100 as delivered" behaviour for undated files.
    out.sort(key=lambda r: r['date'], reverse=True)
    return out[:100]

def _fetch_congress_source(src):
    started = time.time()
    result = {'name': src['name'], 'ok': False, 'rows': [], 'newest': '', 'error': '', 'ms': 0}
    try:
        headers = {"User-Agent": "Mozilla/5.0"}
        if src['kind'] == 'bargo':
            # Identify ourselves honestly: a spoofed browser User-Agent from a
            # datacenter IP is exactly what bot protection tends to refuse.
            headers = {"User-Agent": "PrecisionAlphaAI/1.0 (congress-trades client)", "Accept": "application/json"}
            key = os.environ.get('BARGO_API_KEY')
            if key:
                headers['X-Api-Key'] = key
        if src['kind'] == 'dcapitol':
            key = os.environ.get('DISCLOSED_CAPITOL_KEY', '').strip()
            if not key:
                result['error'] = 'DISCLOSED_CAPITOL_KEY is not set on Render'
                return result
            headers = {"User-Agent": "PrecisionAlphaAI/1.0 (congress-trades client)", "Accept": "application/json",
                       "DC-API-Key": key}
        res = requests.get(src['url'], headers=headers, timeout=15)
        result['ms'] = int((time.time() - started) * 1000)
        snippet = (res.text or '')[:100].replace('\n', ' ').strip()
        if not res.ok:
            # Include the start of the response body — a bare "HTTP 403" doesn't
            # say WHY (rate limit, bot protection, bad key), but the body usually does.
            result['error'] = f"HTTP {res.status_code}" + (f" — {snippet}" if snippet else "")
            if res.status_code == 429 and src['kind'] == 'bargo':
                result['error'] += " (daily limit reached — set BARGO_API_KEY on Render)"
            elif res.status_code == 401 and src['kind'] == 'bargo':
                result['error'] += " (BARGO_API_KEY rejected)"
            elif res.status_code in (401, 403) and src['kind'] == 'dcapitol':
                result['error'] += " (check DISCLOSED_CAPITOL_KEY on Render)"
            return result
        try:
            data = res.json()
        except ValueError:
            result['error'] = f"HTTP {res.status_code} but not JSON ({res.headers.get('Content-Type', 'unknown type')}): {snippet}"
            return result
        rows = data
        if isinstance(data, dict):
            rows = None
            for k in ('trades', 'data', 'results', 'items'):
                if isinstance(data.get(k), list):
                    rows = data[k]
                    break
        if not isinstance(rows, list):
            result['error'] = 'unexpected response shape' + (f" (keys: {list(data)[:8]})" if isinstance(data, dict) else '')
            return result
        if rows:
            result['sample'] = json.dumps(rows[0], default=str)[:400]  # raw first row, for debugging field names
        norm = _normalize_congress_rows(rows)
        result['rows'] = norm
        result['newest'] = max((r['date'] for r in norm), default='')
        result['ok'] = bool(norm)
        if not norm:
            result['error'] = 'no usable trades in response'
    except Exception as e:
        result['ms'] = int((time.time() - started) * 1000)
        result['error'] = f"{type(e).__name__}: {str(e)[:60]}"
    return result

def race_congress_sources():
    ex = ThreadPoolExecutor(max_workers=len(CONGRESS_SOURCES))
    futures = [(s, ex.submit(_fetch_congress_source, s)) for s in CONGRESS_SOURCES]
    results = []
    for s, f in futures:
        try:
            results.append(f.result(timeout=25))
        except Exception as e:
            results.append({'name': s['name'], 'ok': False, 'rows': [], 'newest': '', 'ms': 25000,
                            'error': f"timed out ({type(e).__name__})"})
    ex.shutdown(wait=False)  # don't block on a straggler
    ok = [r for r in results if r['ok']]
    # Best = freshest data first, then breadth (distinct tickers).
    winner = max(ok, key=lambda r: (r['newest'], len({x['ticker'] for x in r['rows']}))) if ok else None
    return results, winner

def get_congress_trades():
    """Recent congressional trades from whichever source wins the race."""
    try:
        results, winner = race_congress_sources()
        for r in results:
            if r['ok']:
                log_congress(f"📡 {r['name']}: {len(r['rows'])} trades, newest {r['newest'] or 'n/a'}, {r['ms']}ms")
            else:
                log_congress(f"❌ {r['name']}: {r['error']} ({r['ms']}ms)")
        congress_state['last_race'] = {
            'time': datetime.now(pytz.timezone('America/New_York')).strftime('%Y-%m-%d %I:%M %p'),
            'winner': winner['name'] if winner else None,
            'sources': [{'name': r['name'], 'ok': r['ok'], 'trades': len(r['rows']),
                         'newest': r['newest'], 'ms': r['ms'], 'error': r['error'],
                         'sample': r.get('sample', '')} for r in results],
        }
        if not winner:
            # Previously this returned a hardcoded list (NVDA/MSFT/AAPL/AMZN/GOOGL) and
            # the engine bought from it as if those were congressional trades. They
            # weren't — and those names are also ones the Auto Engine trades, so the two
            # engines kept buying and selling the same stocks against each other.
            # With no data there is no signal, so buy nothing. congress_scan doesn't
            # mark the day as scanned in this case, so it retries on its next hourly pass.
            log_congress("⛔ All data sources failed — buying nothing today (no hardcoded fallback). Will retry next hour.")
            return []
        log_congress(f"🏁 Using {winner['name']} (freshest data: {winner['newest'] or 'undated'})")
        trades, seen = [], set()
        for row in winner['rows']:
            if row['ticker'] in seen:
                continue
            seen.add(row['ticker'])
            trades.append({'ticker': row['ticker'], 'action': row['action']})
        log_congress(f"Found {len(trades)} unique tickers")
        return trades[:20]
    except Exception as e:
        log_congress(f"Error: {str(e)[:50]}")
        return []

def congress_scan():
    today = datetime.now(pytz.timezone('America/New_York')).strftime('%Y-%m-%d')
    if congress_state['last_scan'] == today:
        log_congress("Already scanned today — skipping")
        return

    if not is_market_hours():
        log_congress("⏰ Outside market hours — will copy when market opens")
        return

    # Weekly trade limit applies across BOTH engines (and manual trades — see
    # /api/orders) so it can't be bypassed by switching which engine trades.
    if RULES['maxTrades'] < 999 and len(engine_state['weekly_trades']) >= RULES['maxTrades']:
        log_congress(f"🔴 Weekly trade limit reached ({len(engine_state['weekly_trades'])}/{int(RULES['maxTrades'])}) — no new buys")
        congress_state['last_scan'] = today
        save_state()
        return

    # Same daily loss limit the Auto Engine obeys: if the account is down by the
    # limit today, no new congressional buys. last_scan is NOT set, so if the
    # account recovers later today the scan still runs. (Selling/stop-losses are
    # handled by the Auto Engine and are never blocked.)
    try:
        _pl = get_real_today_pl()
    except Exception:
        _pl = 0.0
    if _pl <= -RULES['maxDailyLoss']:
        if congress_state.get('loss_logged_day') != today:
            congress_state['loss_logged_day'] = today
            log_congress(f"🔴 Daily loss limit hit (P&L: ${_pl:.2f}, limit ${RULES['maxDailyLoss']:.0f}) — no congressional buys while the account is down this much")
        return

    log_congress("🏛️ Polling all congressional data sources in parallel...")
    trades = get_congress_trades()

    if not trades:
        log_congress("No trades found or error fetching data")
        return

    log_congress(f"Found {len(trades)} recent congressional trades")
    bought = 0

    for trade in trades:
        ticker = trade['ticker']
        action = trade['action']

        if action != 'buy':
            continue

        trade_key = f"{today}_{ticker}"
        if trade_key in congress_state['copied_trades']:
            continue

        if bought >= 3:
            break

        # Re-check the daily loss limit between buys: a few buys can land while P&L moves.
        try:
            _pl_now = cached_real_today_pl()
        except Exception:
            _pl_now = 0.0
        if _pl_now <= -RULES['maxDailyLoss']:
            log_congress(f"🔴 Daily loss limit hit mid-scan (P&L: ${_pl_now:.2f}) — stopping congressional buys")
            break

        # Also stop mid-scan if this batch of buys pushes past the weekly limit.
        if RULES['maxTrades'] < 999 and len(engine_state['weekly_trades']) >= RULES['maxTrades']:
            log_congress(f"🔴 Weekly trade limit reached mid-scan ({len(engine_state['weekly_trades'])}/{int(RULES['maxTrades'])}) — stopping")
            break

        # FIX: enforce the same max-shares-per-stock cap the Auto Engine uses.
        # Without this check, congress_scan() kept re-buying the fallback
        # tickers (NVDA/MSFT/AAPL/AMZN/GOOGL) day after day with no regard
        # for existing position size, since trade_key only blocks the same
        # ticker on the same calendar day — not across days.
        exposure = get_exposure(ticker)
        if exposure is None:
            log_congress(f"⏭ {ticker} — couldn't verify position/open orders, skipping")
            continue
        held, pending_buy, _pending_sell = exposure
        if held < 0:
            log_congress(f"⏭ {ticker} — short position open ({held}), skipping")
            continue
        current_qty = held + pending_buy  # effective exposure incl. queued orders

        cap = rules_for(ticker)['maxSharesPerStock']
        if current_qty >= cap:
            log_congress(f"⏭ {ticker} — max {cap} shares held/pending, skipping{level_tag(ticker)}")
            continue

        try:
            qr = requests.get(f"{ALPACA_DATA_URL}/stocks/{ticker}/trades/latest", headers=alpaca_hdrs(), timeout=10)
            if not qr.ok:
                continue
            price = qr.json().get('trade', {}).get('p', 0)
            if not price or price < 1 or price > 1000:
                continue

            # Cap the buy quantity so we never cross maxSharesPerStock,
            # even when maxPositionSize / price would normally buy more.
            room_left = cap - current_qty
            if price > RULES['maxPositionSize']:
                # 1 share alone is bigger than the per-stock dollar limit: skip it (a stop-loss on a
                # $400-$900 share costs several times what the limit allows).
                log_congress(f"⏭️ {ticker} @ ${price:.2f} — skipped: 1 share is over the ${RULES['maxPositionSize']:g} per-stock limit")
                continue
            qty = max(1, min(room_left, int(RULES['maxPositionSize'] / price)))
            if qty <= 0:
                continue

            log_congress(f"📋 Copying congressional BUY: {ticker} @ ${price:.2f} (holding {current_qty}/{cap})")
            blocked = capital_cap_blocks(price)
            if blocked:
                log_congress(f"⛔ {ticker} — trading-account cap: {blocked}")
                continue

            # Last-second recheck: re-read holdings + open orders right before
            # sending, and shrink or skip so the final total can never pass the cap.
            _ex2 = get_exposure(ticker)
            if _ex2 is None:
                log_congress(f"⏭ {ticker} — couldn't re-verify position right before ordering, skipping")
                continue
            _held2, _pend2, _ = _ex2
            _room2 = cap - (_held2 + _pend2)
            if _room2 <= 0:
                log_congress(f"⏭ {ticker} — recheck: already {_held2 + _pend2}/{cap}, skipping")
                continue
            qty = min(qty, _room2)
            log_congress(f"🔎 CAP AUDIT {ticker}: held {_held2}, pending {_pend2}, cap {cap}, buying {qty} → {_held2 + _pend2 + qty}/{cap}")

            or_ = requests.post(f"{ALPACA_BASE_URL}/orders", headers=alpaca_hdrs(),
                json={"symbol": ticker, "qty": str(qty), "side": "buy", "type": "market", "time_in_force": "day"}, timeout=10)

            if or_.ok:
                congress_state['copied_trades'].append(trade_key)
                # Count congress buys toward the shared weekly trade limit —
                # engine_state['weekly_trades'] is the one counter both
                # engines (and manual trades, see /api/orders) all add to,
                # so the limit can't be bypassed by switching which engine trades.
                engine_state['weekly_trades'].append({'symbol': ticker, 'side': 'buy', 'qty': qty, 'price': price, 'source': 'congress'})
                entry = f"{datetime.now(pytz.timezone('America/New_York')).strftime('%I:%M %p')} · CONGRESS COPY: BUY {qty} {ticker} @ ${price:.2f}"
                congress_state['trade_log'].insert(0, entry)
                congress_state['trade_log'] = congress_state['trade_log'][:50]
                # Save immediately after recording the buy — this is the exact
                # guard that failed on 2026-09-27: if the server restarts
                # before this is persisted, copied_trades reverts to its last
                # saved state and the same ticker can be bought again today.
                save_state()
                log_congress(f"✅ ORDER PLACED: BUY {qty} {ticker} @ ${price:.2f}")
                # No per-trade email — see check_and_send_weekly_email().
                bought += 1
            else:
                log_congress(f"❌ Order failed for {ticker}")

        except Exception as e:
            log_congress(f"Error copying {ticker}: {str(e)[:40]}")
            continue

        time.sleep(1)

    congress_state['last_scan'] = today
    save_state()
    log_congress(f"✓ Congressional scan complete — copied {bought} trades")

def congress_loop():
    while congress_state['running']:
        try:
            congress_scan()
        except Exception as e:
            logger.error(f"Congress engine error: {e}")
            log_congress(f"⚠️ Scan crashed: {type(e).__name__}: {str(e)[:120]}")
        time.sleep(3600)

@app.route("/")
def index():
    return jsonify({"app": "Precision Alpha AI Backend", "status": "running", "mode": "paper-only"})

@app.route("/api/engine/start", methods=["POST"])
@require_api_key
def start_engine():
    if not engine_state['running']:
        engine_state['running'] = True
        save_state()
        threading.Thread(target=engine_loop, daemon=True).start()
        log_scan("🚀 Auto engine started")
    return jsonify({"status": "running"})

@app.route("/api/engine/stop", methods=["POST"])
@require_api_key
def stop_engine():
    engine_state['running'] = False
    save_state()
    log_scan("⏹ Auto engine stopped")
    return jsonify({"status": "stopped"})

@app.route("/api/engine/kill", methods=["POST"])
@require_api_key
def kill_engine():
    engine_state['running'] = False
    congress_state['running'] = False
    save_state()
    log_scan("⛔ KILL SWITCH activated")
    return jsonify({"status": "killed"})


# ───────────── Ideas feed (PAPER ONLY) ─────────────
# The scanner already finds buy signals. Ones the engine will not take by itself are kept here
# as ideas: the person taps Approve (one paper-money market order, then the normal stop-loss and
# profit-taking rules manage it) or Decline. Nothing is ever bought without a tap. Every idea
# remembers its price, so approved and declined ideas can be compared later.
IDEA_DOLLARS = _trail_num("IDEA_DOLLARS", 100)      # about this much per approved idea (at least 1 share)
IDEA_KEEP = 80
IDEA_DECIDED_KEEP = 400

def _ideas_trim(ideas):
    """Keep the newest IDEA_KEEP undecided ideas, but never drop ones you approved or declined (up to IDEA_DECIDED_KEEP),
    so the approved-vs-declined scoreboard keeps its history."""
    seen_open, keep = 0, []
    for i in ideas:
        if i.get('status') in ('approved', 'declined'):
            keep.append(i)
        else:
            seen_open += 1
            if seen_open <= IDEA_KEEP:
                keep.append(i)
    decided = [i for i in keep if i.get('status') in ('approved', 'declined')]
    if len(decided) > IDEA_DECIDED_KEEP:
        drop = set(id(i) for i in decided[IDEA_DECIDED_KEEP:])
        keep = [i for i in keep if id(i) not in drop]
    ideas[:] = keep

def _ideas_list():
    return engine_state.setdefault('ideas', [])

def _et_now():
    return datetime.now(pytz.timezone('America/New_York'))

def idea_consider(symbol, price, ai, vol_data, sentiment, regime, no_buy_now):
    """Record a buy signal the engine itself will not act on. Returns the idea, or None."""
    required, out_of = confluence_threshold_for_regime(regime, symbol)
    agreeing, total, detail = evaluate_confluence(symbol, price, ai, vol_data, sentiment)
    if total == 0:
        return None
    if required is None:
        why = "The market is weak: the S&P 500 is under its 20-day average, so the engine is not allowed to buy."
    elif no_buy_now:
        why = "It is past the paper engine's buy cutoff (%s ET)." % _cutoff_label(PAPER_NO_BUY_AFTER_MIN)
    elif agreeing < min(required, total):
        why = "Only %d of %d signals agree; the engine needs %d." % (agreeing, total, min(required, total))
    else:
        return None   # the engine will take this one itself
    now = _et_now()
    today = now.strftime('%Y-%m-%d')
    ideas = _ideas_list()
    stop_pct = float(RULES.get('maxLossPct', 4))
    rec = None
    for i in ideas:
        if i['symbol'] == symbol and i['status'] == 'pending' and i['date'] == today:
            rec = i
            break
    if rec is None:
        rec = {'id': uuid.uuid4().hex[:8], 'symbol': symbol, 'status': 'pending', 'date': today,
               'created': now.strftime('%I:%M %p'), 'first_price': round(float(price), 2)}
        ideas.insert(0, rec)
    rec.update({'price': round(float(price), 2), 'updated': now.strftime('%I:%M %p'),
                'why_not': why, 'signals': "%d of %d" % (agreeing, total),
                'signal_detail': [[n, bool(ok)] for n, ok in detail],
                'reason': str(ai.get('reason', ''))[:200], 'confidence': ai.get('confidence', 0),
                'stop_pct': stop_pct, 'stop_price': round(float(price) * (1 - stop_pct / 100.0), 2),
                'market': regime.get('label', '')})
    _ideas_trim(ideas)
    return rec

def _idea_last_price(sym):
    try:
        r = requests.get(f"{ALPACA_DATA_URL}/stocks/{sym}/trades/latest", headers=alpaca_hdrs(), timeout=8)
        if r.ok:
            return float(r.json().get('trade', {}).get('p') or 0) or None
    except Exception:
        pass
    return None

@app.route("/api/ideas")
@require_api_key
def ideas_route():
    """Pending ideas (today's), and recent decisions with how each has moved since."""
    try:
        today = _et_now().strftime('%Y-%m-%d')
        ideas = _ideas_list()
        for i in ideas:
            if i['status'] == 'pending' and i['date'] != today:
                i['status'] = 'expired'
        shown = [i for i in ideas if i['status'] == 'pending'][:12] + [i for i in ideas if i['status'] != 'pending'][:20]
        decided = [i for i in ideas if i['status'] in ('approved', 'declined')]
        prices = {}
        for sym in {i['symbol'] for i in shown + decided}:
            prices[sym] = _idea_last_price(sym)
        def _row(i):
            p = prices.get(i['symbol'])
            base = i.get('approved_price') or i.get('price') or i.get('first_price')
            row = dict(i)
            row['now_price'] = p
            row['move_pct'] = round((p - base) / base * 100.0, 2) if (p and base) else None
            return row
        out = [_row(i) for i in shown]
        allrows = [_row(i) for i in decided]
        def _avg(status):
            v = [r['move_pct'] for r in allrows if r['status'] == status and r['move_pct'] is not None]
            return (round(sum(v) / len(v), 2), len(v)) if v else (None, 0)
        a, an = _avg('approved'); d, dn = _avg('declined')
        return jsonify({"ideas": out, "approved_avg_move_pct": a, "approved_count": an,
                        "declined_avg_move_pct": d, "declined_count": dn,
                        "idea_dollars": IDEA_DOLLARS, "market_open": bool(is_market_hours()),
                        "note": "Paper money only. Nothing is bought without your tap."})
    except Exception as e:
        logger.warning(f"ideas_route: {e}")
        return jsonify({"error": "could not load ideas"}), 500

def _idea_find(iid):
    for i in _ideas_list():
        if i.get('id') == iid:
            return i
    return None

@app.route("/api/ideas/<iid>/decline", methods=["POST"])
@require_api_key
def idea_decline_route(iid):
    i = _idea_find(iid)
    if not i:
        return jsonify({"error": "idea not found"}), 404
    if i['status'] != 'pending':
        return jsonify({"error": "already " + i['status']}), 409
    i['status'] = 'declined'
    i['decided'] = _et_now().strftime('%Y-%m-%d %I:%M %p')
    i['declined_price'] = i.get('price')
    return jsonify({"ok": True, "idea": i})

@app.route("/api/ideas/<iid>/approve", methods=["POST"])
@require_api_key
def idea_approve_route(iid):
    """One paper-money market order. Refused when the market is closed, the idea is stale,
    today's loss limit is hit, or the money cap would be passed."""
    i = _idea_find(iid)
    if not i:
        return jsonify({"error": "idea not found"}), 404
    if i['status'] != 'pending':
        return jsonify({"error": "already " + i['status']}), 409
    if i['date'] != _et_now().strftime('%Y-%m-%d'):
        i['status'] = 'expired'
        return jsonify({"error": "This idea is from an earlier day. Ideas are only good for the day they appear."}), 409
    if not is_market_hours():
        return jsonify({"error": "The market is closed. Try again when it is open."}), 409
    sym = i['symbol']
    try:
        if get_real_today_pl() <= -RULES['maxDailyLoss']:
            return jsonify({"error": "Today's loss limit is already hit, so no new buys."}), 409
    except Exception:
        return jsonify({"error": "Could not check today's profit and loss, so nothing was bought."}), 502
    price = _idea_last_price(sym)
    if not price:
        return jsonify({"error": "Could not get a current price."}), 502
    if price > IDEA_DOLLARS * 3:
        return jsonify({"error": "One share costs $%.2f, more than three times the $%d per idea." % (price, IDEA_DOLLARS)}), 409
    qty = max(1, int(IDEA_DOLLARS // price))
    blocked = capital_cap_blocks(price * qty)
    if blocked:
        return jsonify({"error": "Money cap: " + blocked}), 409
    exposure = get_exposure(sym)
    if exposure is not None:
        gb = gap_guard_blocks(sym, price * qty, exposure[0] if exposure[0] > 0 else 0)
        if gb:
            return jsonify({"error": "Overnight-gap guard: " + gb}), 409
    if exposure is None:
        return jsonify({"error": "Could not verify the current position, so nothing was bought."}), 502
    held, pending_buy, _ps = exposure
    if held < 0:
        return jsonify({"error": "A short position is open in this stock. Nothing was bought."}), 409
    r = requests.post(f"{ALPACA_BASE_URL}/orders", headers=alpaca_hdrs(), timeout=10,
                      json={"symbol": sym, "qty": str(qty), "side": "buy", "type": "market", "time_in_force": "day"})
    if not r.ok:
        return jsonify({"error": "The broker refused the order."}), 502
    note_trade(sym, 'buy')
    i['status'] = 'approved'
    i['approved_price'] = round(price, 2)
    i['qty'] = qty
    i['decided'] = _et_now().strftime('%Y-%m-%d %I:%M %p')
    log_scan(f"✅ {sym} — BUY {qty} at ${price:.2f} (YOU APPROVED this idea, paper money). Stop-loss and profit-taking now manage it.")
    return jsonify({"ok": True, "idea": i, "qty": qty, "price": round(price, 2)})

@app.route("/api/engine/status")
def engine_status():
    return jsonify({
        "running": engine_state['running'],
        "weekly_trades": len(engine_state['weekly_trades']),
        # Real account figure (equity - last close equity), the same one the daily
        # loss limit uses. This used to be engine_state['today_pl'], a counter that
        # resets on every deploy and gets adjusted by individual sells, so the
        # dashboard card disagreed with the top bar.
        "today_pl": round(cached_real_today_pl(), 2),
        "scan_log": engine_state['scan_log'][:30],
        "trade_log": engine_state['trade_log'][:20],
        "customer_feed": engine_state['customer_feed'][:30],
        "is_market_hours": is_market_hours(),
        "no_buy_after": _cutoff_label(PAPER_NO_BUY_AFTER_MIN),
        "ai_health": {"ok": ai_health['fails'] < 3, "kind": ai_health['kind'],
                      "message": ai_health['message'], "since": ai_health['since'],
                      "last_ok": ai_health['last_ok']},
    })

@app.route("/api/engine/why-not")
def engine_why_not():
    """Latest decision for every stock the engine scans, in plain English."""
    rows = []
    for sym in MARKET_SCAN_LIST:
        w = why_not.get(sym)
        rows.append({"symbol": sym, "kind": w["kind"] if w else "none",
                     "plain": w["plain"] if w else "Not looked at yet since the server last restarted.",
                     "time": w["time"] if w else ""})
    return jsonify({"market_open": is_market_hours(), "rows": rows})

@app.route("/api/congress/status")
def congress_status():
    return jsonify({
        "running": congress_state['running'],
        "last_scan": congress_state['last_scan'],
        "scan_log": congress_state['scan_log'][:20],
        "trade_log": congress_state['trade_log'][:20],
        "last_race": congress_state.get('last_race'),
        "copied_today": len([t for t in congress_state['copied_trades'] if t.startswith(datetime.now(pytz.timezone('America/New_York')).strftime('%Y-%m-%d'))]),
    })

@app.route("/api/congress/start", methods=["POST"])
@require_api_key
def start_congress():
    if not congress_state['running']:
        congress_state['running'] = True
        save_state()
        threading.Thread(target=congress_loop, daemon=True).start()
        log_congress("🏛️ Congressional copy engine started")
    return jsonify({"status": "running"})

@app.route("/api/congress/stop", methods=["POST"])
@require_api_key
def stop_congress():
    congress_state['running'] = False
    save_state()
    log_congress("⏹ Congressional copy engine stopped")
    return jsonify({"status": "stopped"})

@app.route("/api/congress/scan", methods=["POST"])
@require_api_key
def manual_congress_scan():
    congress_state['last_scan'] = ''
    threading.Thread(target=congress_scan, daemon=True).start()
    return jsonify({"status": "scanning"})

@app.route("/api/bars/<symbol>")
def get_bars(symbol):
    start, end = request.args.get('start', ''), request.args.get('end', '')
    if not (_SYMBOL_RE.fullmatch(symbol) and _ISO_RE.fullmatch(start) and _ISO_RE.fullmatch(end)):
        return jsonify({"error": "invalid input"}), 400
    try:
        params = {'timeframe': '1Day', 'limit': 5}
        if start:
            params['start'] = start
        if end:
            params['end'] = end
        res = requests.get(f"{ALPACA_DATA_URL}/stocks/{symbol}/bars", params=params, headers=alpaca_hdrs(), timeout=10)
        return jsonify(res.json()), res.status_code
    except Exception as e: return _safe_err(e)

# ---- Options: Step 1 (contract lookup only, no order placement yet) ----
# GET /v2/options/contracts is a TRADING API endpoint (same host as /v2/orders
# and /v2/positions), not the market-data host — hence ALPACA_BASE_URL here,
# same as everything else in this file, not ALPACA_DATA_URL.
@app.route("/api/options/contracts/<symbol>")
def get_option_contracts(symbol):
    """Browse available option contracts for an underlying symbol.
    Query params (all optional, passed straight through to Alpaca):
      expiration_date (YYYY-MM-DD), expiration_date_gte, expiration_date_lte,
      type (call/put), strike_price_gte, strike_price_lte, limit, page_token
    Alpaca's default (no expiration filter) only returns contracts expiring
    by the upcoming weekend, so the frontend should let the person pick a
    date range rather than relying on that default for anything useful.
    """
    if not _SYMBOL_RE.fullmatch(symbol):
        return jsonify({"error": "invalid symbol"}), 400
    try:
        params = {"underlying_symbols": symbol.upper()}
        passthrough = ['expiration_date', 'expiration_date_gte', 'expiration_date_lte',
                        'type', 'strike_price_gte', 'strike_price_lte', 'limit', 'page_token', 'status']
        for key in passthrough:
            val = request.args.get(key)
            if val:
                params[key] = val
        res = requests.get(f"{ALPACA_BASE_URL}/options/contracts", headers=alpaca_hdrs(), params=params, timeout=15)
        return jsonify(res.json()), res.status_code
    except Exception as e:
        return _safe_err(e)

@app.route("/api/options/contracts/lookup/<contract_symbol>")
def get_single_option_contract(contract_symbol):
    """Fetch one contract's full details by its OCC symbol (or Alpaca's
    internal contract id) — used once a specific strike/expiration is picked,
    to confirm it's tradable before building an order leg from it."""
    if not _CONTRACT_RE.fullmatch(contract_symbol):
        return jsonify({"error": "invalid contract"}), 400
    try:
        res = requests.get(f"{ALPACA_BASE_URL}/options/contracts/{contract_symbol}", headers=alpaca_hdrs(), timeout=10)
        return jsonify(res.json()), res.status_code
    except Exception as e:
        return _safe_err(e)

@app.route("/api/options/quote/<contract_symbol>")
def get_option_live_quote(contract_symbol):
    """Live bid/ask/mid for ONE option contract — used by the Risk/Reward
    display to price a single order or a spread's net debit/credit before
    you submit. Same v1beta1 snapshots endpoint the Edge Scanner uses,
    just for one symbol instead of a whole scan."""
    if not _CONTRACT_RE.fullmatch(contract_symbol):
        return jsonify({"error": "invalid contract"}), 400
    try:
        res = requests.get(f"{ALPACA_OPTIONS_DATA_URL}/options/snapshots",
                            headers=alpaca_hdrs(),
                            params={'symbols': contract_symbol}, timeout=10)
        if not res.ok:
            return jsonify({"error": f"HTTP {res.status_code}"}), res.status_code
        snap = res.json().get('snapshots', {}).get(contract_symbol)
        if not snap:
            return jsonify({"error": "No quote available for this contract"}), 404
        quote = snap.get('latestQuote') or {}
        bid, ask = quote.get('bp'), quote.get('ap')
        try:
            bid = float(bid) if bid is not None else None
            ask = float(ask) if ask is not None else None
        except (TypeError, ValueError):
            bid = ask = None
        mid = round((bid + ask) / 2, 4) if bid is not None and ask is not None else None
        return jsonify({"symbol": contract_symbol, "bid": bid, "ask": ask, "mid": mid})
    except Exception as e:
        return _safe_err(e)

@app.route("/api/options/orders", methods=["POST"])
@require_api_key
def place_option_order():
    """Step 2: single-leg option orders only (buy/sell one call or put).
    Multi-leg (order_class: mleg) spreads are Step 3 — not built yet.

    A single-leg option order uses the SAME /v2/orders endpoint as stock
    orders — Alpaca tells equity and option orders apart by the symbol
    format (a ticker like 'AAPL' vs a 21-char OCC symbol like
    'AAPL260928C00250000'), so no order_class or position_intent is needed
    here, same as a plain stock buy/sell.
    """
    try:
        data = request.get_json() or {}
        contract_symbol = data.get('symbol', '').strip()
        side = str(data.get('side', '')).lower()
        qty = data.get('qty')
        order_type = data.get('type', 'market')
        limit_price = data.get('limit_price')

        if not contract_symbol or len(contract_symbol) < 15:
            return jsonify({"error": "Missing or invalid option contract symbol (expected OCC format)"}), 400
        if side not in ('buy', 'sell'):
            return jsonify({"error": "side must be 'buy' or 'sell'"}), 400
        try:
            qty = int(qty)
            if qty <= 0:
                raise ValueError()
        except (TypeError, ValueError):
            return jsonify({"error": "qty must be a positive integer (number of contracts)"}), 400

        order_payload = {
            "symbol": contract_symbol, "qty": str(qty), "side": side,
            "type": order_type, "time_in_force": "day"
        }
        if order_type == 'limit':
            if not limit_price:
                return jsonify({"error": "limit_price is required for limit orders"}), 400
            order_payload["limit_price"] = str(limit_price)

        res = requests.post(f"{ALPACA_BASE_URL}/orders", headers=alpaca_hdrs(), json=order_payload, timeout=10)
        if res.ok:
            entry = f"{datetime.now(pytz.timezone('America/New_York')).strftime('%I:%M %p')} · OPTION {side.upper()} {qty}x {contract_symbol}"
            engine_state['trade_log'].insert(0, entry)
            engine_state['trade_log'] = engine_state['trade_log'][:50]
            save_state()
            log_scan(f"🎯 OPTION ORDER PLACED: {side.upper()} {qty}x {contract_symbol}")
        return jsonify(res.json()), res.status_code
    except Exception as e:
        return _safe_err(e)

@app.route("/api/options/orders/multi-leg", methods=["POST"])
@require_api_key
def place_multi_leg_option_order():
    """Step 3: multi-leg spreads (e.g. buy one call, sell another — a
    vertical spread) submitted as ONE atomic order via order_class: 'mleg'.

    Unlike single-leg orders, Alpaca requires this on a distinct payload
    shape: a top-level qty (how many of the whole spread combo to trade,
    usually 1) plus a 'legs' array where each leg carries its OWN symbol,
    side, ratio_qty (how that leg scales relative to the top-level qty —
    almost always 1 for a simple 2-leg spread), and position_intent
    ('buy_to_open'/'sell_to_open' for a new spread). All legs fill together
    or the whole order is rejected — there's no partial-spread state.

    Expected request body:
      { "legs": [ {"symbol": "...", "side": "buy"}, {"symbol": "...", "side": "sell"} ],
        "qty": 1, "type": "market", "limit_price": optional }
    """
    try:
        data = request.get_json() or {}
        legs_in = data.get('legs', [])
        qty = data.get('qty', 1)
        order_type = data.get('type', 'market')
        limit_price = data.get('limit_price')

        if not isinstance(legs_in, list) or len(legs_in) < 2 or len(legs_in) > 4:
            return jsonify({"error": "legs must be a list of 2-4 contracts"}), 400
        try:
            qty = int(qty)
            if qty <= 0:
                raise ValueError()
        except (TypeError, ValueError):
            return jsonify({"error": "qty must be a positive integer"}), 400

        legs_payload = []
        for i, leg in enumerate(legs_in):
            symbol = str(leg.get('symbol', '')).strip()
            side = str(leg.get('side', '')).lower()
            ratio_qty = leg.get('ratio_qty', 1)
            if not symbol or len(symbol) < 15:
                return jsonify({"error": f"Leg {i+1}: missing or invalid OCC contract symbol"}), 400
            if side not in ('buy', 'sell'):
                return jsonify({"error": f"Leg {i+1}: side must be 'buy' or 'sell'"}), 400
            try:
                ratio_qty = int(ratio_qty)
                if ratio_qty <= 0:
                    raise ValueError()
            except (TypeError, ValueError):
                return jsonify({"error": f"Leg {i+1}: ratio_qty must be a positive integer"}), 400
            legs_payload.append({
                "symbol": symbol, "side": side, "ratio_qty": str(ratio_qty),
                "position_intent": "buy_to_open" if side == "buy" else "sell_to_open",
            })

        order_payload = {
            "order_class": "mleg", "qty": str(qty), "type": order_type,
            "time_in_force": "day", "legs": legs_payload,
        }
        if order_type == 'limit':
            if not limit_price:
                return jsonify({"error": "limit_price is required for limit orders"}), 400
            order_payload["limit_price"] = str(limit_price)

        res = requests.post(f"{ALPACA_BASE_URL}/orders", headers=alpaca_hdrs(), json=order_payload, timeout=10)
        if res.ok:
            leg_desc = ' / '.join(f"{l['side'].upper()} {l['symbol']}" for l in legs_payload)
            entry = f"{datetime.now(pytz.timezone('America/New_York')).strftime('%I:%M %p')} · SPREAD ({qty}x): {leg_desc}"
            engine_state['trade_log'].insert(0, entry)
            engine_state['trade_log'] = engine_state['trade_log'][:50]
            save_state()
            log_scan(f"🎯🎯 MULTI-LEG ORDER PLACED: {leg_desc}")
        else:
            logger.error(f"Multi-leg order rejected: HTTP {res.status_code} — {res.text[:300]}")
        return jsonify(res.json()), res.status_code
    except Exception as e:
        return _safe_err(e)

# ---- Options: Edge Score scanner ----
# This is a DETERMINISTIC heuristic, not AI-driven and not investment advice.
# It scores near-the-money contracts on three things, each 0-100:
#   - liquidity_score: tighter bid/ask spread = more reliably tradable
#   - delta_score: rewards contracts near 0.45 |delta| — meaningful leverage
#     to the underlying's move without being so deep ITM/OTM it's basically
#     just the stock (high delta) or basically a lottery ticket (low delta)
#   - iv_score: rewards moderate implied volatility — very high IV means
#     you're paying a lot for the option's time value; very low IV means
#     little upside is priced in either way
# The 0.45 delta and 35% IV "sweet spots" below are reasonable starting
# points, not backtested constants — tune them once you've watched this
# against real market behavior for a while.
# NOTE: Alpaca's free/indicative options feed does not expose per-contract
# daily volume (it's null), so "unusual volume today" isn't something this
# can score on the free tier — spread + delta + IV are what's available.
def score_option_contract(bid, ask, delta, iv):
    if bid is None or ask is None or bid <= 0 or ask <= 0 or ask < bid:
        return None  # no usable quote — exclude rather than guess
    mid = (bid + ask) / 2
    spread_pct = (ask - bid) / mid if mid > 0 else 1.0
    liquidity_score = max(0, 100 - spread_pct * 100 * 5)

    if delta is None:
        delta_score = 40  # unknown — treat as below-average confidence, not zero
    else:
        delta_score = max(0, 100 - abs(abs(delta) - 0.45) * 200)

    if iv is None:
        iv_score = 50
    else:
        iv_score = max(0, 100 - abs(iv - 0.35) * 150)

    edge_score = round(liquidity_score * 0.4 + delta_score * 0.35 + iv_score * 0.25)
    return {
        'edge_score': edge_score, 'mid_price': round(mid, 2),
        'spread_pct': round(spread_pct * 100, 1),
        'delta': round(delta, 3) if delta is not None else None,
        'iv': round(iv * 100, 1) if iv is not None else None,
    }

def build_option_reason(scored, contract_type):
    parts = []
    if scored['spread_pct'] < 5:
        parts.append("tight spread")
    elif scored['spread_pct'] > 15:
        parts.append("wide spread — costly to enter/exit")
    if scored['delta'] is not None:
        d = abs(scored['delta'])
        if 0.35 <= d <= 0.55:
            parts.append(f"delta {scored['delta']} in a solid leverage range")
        elif d > 0.55:
            parts.append(f"delta {scored['delta']} — trades close to the stock itself")
        else:
            parts.append(f"delta {scored['delta']} — cheap but low odds of finishing in the money")
    if scored['iv'] is not None:
        if scored['iv'] > 60:
            parts.append(f"IV {scored['iv']}% is elevated — you're paying up for it")
        elif scored['iv'] < 20:
            parts.append(f"IV {scored['iv']}% is low — cheaper premium")
    return "; ".join(parts) if parts else "Limited data available for this contract."

@app.route("/api/options/edge-scan")
def options_edge_scan():
    """Scans near-the-money contracts across a list of underlyings and
    returns the top-scoring candidates by Edge Score. See score_option_contract
    for exactly what's being measured and its limitations."""
    try:
        symbols_param = request.args.get('symbols', '')
        symbols = [s.strip().upper() for s in symbols_param.split(',') if s.strip()] or MARKET_SCAN_LIST[:8]
        min_days = int(request.args.get('min_days', 7))
        max_days = int(request.args.get('max_days', 45))
        moneyness_pct = float(request.args.get('moneyness_pct', 15))
        top_n = int(request.args.get('top_n', 8))
        opt_type = request.args.get('type', '')  # '', 'call', or 'put'

        today = datetime.utcnow().date()
        exp_gte = (today + timedelta(days=min_days)).isoformat()
        exp_lte = (today + timedelta(days=max_days)).isoformat()

        all_candidates = []
        skipped = []

        for symbol in symbols:
            try:
                pr = requests.get(f"{ALPACA_DATA_URL}/stocks/{symbol}/trades/latest", headers=alpaca_hdrs(), timeout=10)
                price = pr.json().get('trade', {}).get('p', 0) if pr.ok else 0
                if not price:
                    skipped.append(f"{symbol}: no live price"); continue

                strike_low = round(price * (1 - moneyness_pct / 100), 2)
                strike_high = round(price * (1 + moneyness_pct / 100), 2)
                params = {
                    'underlying_symbols': symbol, 'expiration_date_gte': exp_gte,
                    'expiration_date_lte': exp_lte, 'strike_price_gte': strike_low,
                    'strike_price_lte': strike_high, 'limit': 90, 'status': 'active',
                }
                if opt_type:
                    params['type'] = opt_type
                cr = requests.get(f"{ALPACA_BASE_URL}/options/contracts", headers=alpaca_hdrs(), params=params, timeout=15)
                if not cr.ok:
                    skipped.append(f"{symbol}: contracts lookup failed"); continue
                contracts = cr.json().get('option_contracts', [])
                if not contracts:
                    skipped.append(f"{symbol}: no contracts in range"); continue

                contract_info = {c['symbol']: c for c in contracts}
                contract_symbols = list(contract_info.keys())[:90]

                sr = requests.get(f"{ALPACA_OPTIONS_DATA_URL}/options/snapshots",
                                   headers=alpaca_hdrs(),
                                   params={'symbols': ','.join(contract_symbols), 'limit': len(contract_symbols)},
                                   timeout=15)
                if not sr.ok:
                    skipped.append(f"{symbol}: snapshot lookup failed ({sr.status_code})"); continue
                snapshots = sr.json().get('snapshots', {})

                for csym, snap in snapshots.items():
                    info = contract_info.get(csym)
                    if not info:
                        continue
                    quote = snap.get('latestQuote') or {}
                    greeks = snap.get('greeks') or {}
                    bid, ask = quote.get('bp'), quote.get('ap')
                    delta = greeks.get('delta')
                    iv = snap.get('impliedVolatility')
                    try:
                        bid = float(bid) if bid is not None else None
                        ask = float(ask) if ask is not None else None
                        delta = float(delta) if delta is not None else None
                        iv = float(iv) if iv is not None else None
                    except (TypeError, ValueError):
                        continue

                    scored = score_option_contract(bid, ask, delta, iv)
                    if scored is None:
                        continue
                    all_candidates.append({
                        'underlying': symbol, 'contract_symbol': csym,
                        'type': info.get('type'), 'strike_price': info.get('strike_price'),
                        'expiration_date': info.get('expiration_date'),
                        'underlying_price': price,
                        **scored,
                        'reason': build_option_reason(scored, info.get('type')),
                    })
            except Exception as e:
                skipped.append(f"{symbol}: {str(e)[:60]}")
                continue

        all_candidates.sort(key=lambda c: c['edge_score'], reverse=True)
        return jsonify({
            'candidates': all_candidates[:top_n],
            'scanned_symbols': symbols,
            'skipped': skipped,
            'total_candidates_found': len(all_candidates),
        })
    except Exception as e:
        return _safe_err(e)


    try:
        res = requests.get(f"{ALPACA_DATA_URL}/stocks/{symbol}/trades/latest", headers=alpaca_hdrs(), timeout=10)
        return jsonify(res.json()), res.status_code
    except Exception as e: return _safe_err(e)

@app.route("/api/account")
def get_account():
    try:
        res = requests.get(f"{ALPACA_BASE_URL}/account", headers=alpaca_hdrs(), timeout=10)
        return jsonify(res.json()), res.status_code
    except Exception as e: return _safe_err(e)

@app.route("/api/positions")
def get_positions():
    try:
        res = requests.get(f"{ALPACA_BASE_URL}/positions", headers=alpaca_hdrs(), timeout=10)
        return jsonify(res.json()), res.status_code
    except Exception as e: return _safe_err(e)

@app.route("/api/orders", methods=["GET","POST"])
def orders():
    # Only the POST side (placing an order) needs the key — GET (reading
    # order history) stays open like the other read-only routes.
    if request.method == "POST":
        if not _has_valid_api_key() and not _is_owner(current_user()):
            return jsonify({"error": "unauthorized"}), 401
    try:
        if request.method == "POST":
            order_data = request.get_json() or {}
            side = str(order_data.get('side', '')).lower()
            # Weekly trade limit applies to manual buys too — otherwise it's
            # trivially bypassed by just placing trades from the Trade page
            # instead of letting an engine do it. Sells aren't gated: closing
            # a position shouldn't be blocked by a limit meant to cap new exposure.
            reset_if_needed()
            if side == 'buy' and RULES['maxTrades'] < 999 and len(engine_state['weekly_trades']) >= RULES['maxTrades']:
                return jsonify({"message": f"Weekly trade limit reached ({len(engine_state['weekly_trades'])}/{int(RULES['maxTrades'])})"}), 429
            if side == 'buy' and str(order_data.get('symbol', '')).isalpha():
                try:
                    log_scan(f"🔎 MANUAL BUY from Trade page: {order_data.get('qty')} {order_data.get('symbol')}")
                except Exception:
                    pass
            res = requests.post(f"{ALPACA_BASE_URL}/orders", headers=alpaca_hdrs(), json=order_data, timeout=10)
            if res.ok and side == 'buy':
                engine_state['weekly_trades'].append({
                    'symbol': order_data.get('symbol', ''), 'side': 'buy',
                    'qty': order_data.get('qty', ''), 'price': 0, 'source': 'manual'
                })
                save_state()
        else:
            status = request.args.get('status', 'all')
            if status not in ('all', 'open', 'closed'):
                status = 'all'
            try:
                limit = max(1, min(500, int(request.args.get('limit', '50'))))
            except ValueError:
                limit = 50
            q = f"status={status}&limit={limit}"
            after = request.args.get('after', '')
            if after and re.fullmatch(r'[0-9TZ:.+-]{8,40}', after):  # ISO timestamp only
                q += f"&after={after}"
            res = requests.get(f"{ALPACA_BASE_URL}/orders?{q}", headers=alpaca_hdrs(), timeout=10)
        return jsonify(res.json()), res.status_code
    except Exception as e: return _safe_err(e)

@app.route("/api/ai/analyze", methods=["POST"])
@require_api_key
def ai_analyze():
    try:
        data = request.get_json() or {}
        try:
            max_tokens = max(1, min(1000, int(data.get("max_tokens", 500))))
        except (TypeError, ValueError):
            max_tokens = 500
        prompt = str(data.get("prompt", ""))[:8000]
        res = requests.post("https://api.anthropic.com/v1/messages",
            headers={"x-api-key": ANTHROPIC_API_KEY, "anthropic-version": "2023-06-01", "Content-Type": "application/json"},
            json={"model": "claude-haiku-4-5-20251001", "max_tokens": max_tokens, "messages": [{"role": "user", "content": prompt}]},
            timeout=25)
        return jsonify(res.json()), res.status_code
    except Exception as e: return _safe_err(e)



_ledger_force_ts = {'t': 0.0}

@app.route("/api/profit/ledger")
def profit_ledger():
    """Banked (realized) profit kept separate from money still at risk."""
    if request.args.get('sync') and time.time() - _ledger_force_ts['t'] >= 30:   # at most one forced resync per 30 s
        _ledger_force_ts['t'] = time.time()
        _reset_ledger_lock()  # ?sync=1: force a fresh sync, even if a lock is stuck
        sync_ledger_from_fills(force=True)
    sweep_vault_if_due()
    led = _ledger()
    est = datetime.now(pytz.timezone('America/New_York'))
    day, wk = est.strftime('%Y-%m-%d'), get_week_key()
    unrealized = open_positions = invested = None
    try:
        pr = requests.get(f"{ALPACA_BASE_URL}/positions", headers=alpaca_hdrs(), timeout=10)
        if pr.ok:
            plist = pr.json()
            open_positions = len(plist)
            unrealized = round(sum(float(p.get('unrealized_pl', 0)) for p in plist), 2)
            invested = round(sum(float(p.get('cost_basis', 0)) for p in plist if float(p.get('qty', 0)) > 0), 2)
    except Exception as e:
        logger.error(f"ledger positions lookup failed: {e}")
    by_symbol = {}
    for e in led['entries']:
        by_symbol[e['symbol']] = round(by_symbol.get(e['symbol'], 0.0) + e['pnl'], 2)
    return jsonify({
        "realized_today": led['by_day'].get(day, 0.0),
        "realized_week": led['by_week'].get(wk, 0.0),
        "realized_total": led['total'],
        "tracking_since": led['since'],
        "ledger_source": "alpaca_fills",
        "ledger_last_sync": _ledger_sync['last_sync'],
        "ledger_sync_ok": _ledger_sync['ok'],
        "ledger_debug": {"pid": os.getpid(), "lock_held": _ledger_lock.locked(),
                         "attempts": _ledger_sync['attempts'], "skipped_busy": _ledger_sync['skipped_busy'],
                         "error": _ledger_sync['error'],
                         "seconds_since_boot": round(time.time() - _ledger_sync['booted']),
                         "threads": threading.active_count()},
        "fills_loaded": _ledger_sync['fills'],
        "unmatched_sell_shares": _ledger_sync['unmatched'],
        "unmatched_sells": _ledger_sync['unmatched_rows'],
        "history_window": {"history_from": LEDGER_HISTORY_FROM, "earliest_fill_loaded": _ledger_sync['first_fill']},
        "pl_basis": "today's 9:30 AM opening equity",
        "unrealized_open": unrealized,
        "open_positions": open_positions,
        "account_change_today": round(get_real_today_pl(), 2),
        "vault": {
            "trading_start": _vault()['trading_start'],
            "trading_balance": vault_trading_balance(),
            "vault_balance": vault_balance(),
            "taken_out": _vault()['taken_out'],
            "tax_pct": _vault()['tax_pct'],
            "tax_reserved": round(min(_vault()['tax_reserved'], vault_balance()), 2),
            "keep_balance": round(vault_balance() - min(_vault()['tax_reserved'], vault_balance()), 2),
            "history": _vault()['history'][:8],
            "invested": invested,
            "room_left": None if invested is None else round(vault_trading_balance() - invested, 2),
            "cap_enabled": _vault()['cap_enabled'],
            "refill_first": _vault()['refill_first'],
        },
        "by_symbol": dict(sorted(by_symbol.items(), key=lambda kv: kv[1], reverse=True)),
        "recent": led['entries'][:25],
    })

# ---- Tax summary (information only, not tax advice) ----
# Matches every sell against earlier buys of the same stock (first in, first out),
# marks each piece short-term (held 365 days or less) or long-term, and flags losses
# that MAY be wash sales (another buy of the same stock within 30 days either side).
# Wash sales are only FLAGGED, never adjusted: a tax preparer decides those.
def _tax_pieces(fills):
    from collections import deque
    et = pytz.timezone('America/New_York')
    lots, buys, pieces, unmatched = {}, {}, [], 0.0
    for f in sorted(fills, key=lambda x: x.get('transaction_time') or ''):
        try:
            sym, q, p = f['symbol'], float(f['qty']), float(f['price'])
            t = datetime.fromisoformat(f['transaction_time'].replace('Z', '+00:00')).astimezone(et).date()
        except Exception:
            continue
        side = str(f.get('side', '')).lower()
        if q <= 0 or p <= 0 or side not in ('buy', 'sell'):
            continue
        mult = 100 if _OCC_RE.match(sym) else 1
        dq = lots.setdefault(sym, deque())
        if side == 'buy':
            buys.setdefault(sym, []).append((t, f.get('id')))
            dq.append([q, p, t, f.get('id')])
            continue
        remaining = q
        while remaining > 1e-9 and dq:
            lot = dq[0]
            m = min(lot[0], remaining)
            gain = round((p - lot[1]) * m * mult, 2)
            pieces.append({'symbol': sym, 'qty': int(m) if m % 1 == 0 else round(m, 4),
                           'acquired': lot[2].isoformat(), 'sold': t.isoformat(),
                           'proceeds': round(p * m * mult, 2), 'cost': round(lot[1] * m * mult, 2),
                           'gain': gain, 'term': 'long' if (t - lot[2]).days > 365 else 'short', '_buy_id': lot[3]})
            lot[0] -= m
            remaining -= m
            if lot[0] <= 1e-9:
                dq.popleft()
        if remaining > 1e-9:
            unmatched += remaining
    for pc in pieces:
        pc['possible_wash_sale'] = False
        if pc['gain'] < 0:
            sd = datetime.strptime(pc['sold'], '%Y-%m-%d').date()
            pc['possible_wash_sale'] = any(bid != pc['_buy_id'] and abs((d - sd).days) <= 30 for d, bid in buys.get(pc['symbol'], []))
    for pc in pieces:
        pc.pop('_buy_id', None)
    return pieces, round(unmatched, 2)

def _tax_report(fills, year, rate_pct):
    pieces, unmatched = _tax_pieces(fills)
    yp = [p for p in pieces if p['sold'].startswith(str(year))]
    def agg(term):
        rows = [p for p in yp if p['term'] == term]
        g = round(sum(p['gain'] for p in rows if p['gain'] > 0), 2)
        l = round(sum(p['gain'] for p in rows if p['gain'] < 0), 2)
        return {'gains': g, 'losses': l, 'net': round(g + l, 2)}
    st, lt = agg('short'), agg('long')
    net = round(st['net'] + lt['net'], 2)
    return {'year': year, 'short_term': st, 'long_term': lt, 'net': net,
            'rate_pct': rate_pct, 'estimated_tax': round(max(0.0, net) * rate_pct / 100.0, 2),
            'possible_wash_sales': sum(1 for p in yp if p['possible_wash_sale']),
            'unmatched_sell_shares': unmatched, 'rows': yp}

def _fetch_fills_conn(conn, after_iso):
    """All fills since after_iso for one account (used for the live account's tax summary). None if unreadable."""
    out, params = [], {'direction': 'asc', 'page_size': 100, 'after': after_iso}
    for _ in range(80):
        r = requests.get(f"{conn['base']}/account/activities/FILL", headers=conn['hdrs'], params=params, timeout=20)
        if not r.ok:
            return None
        rows = r.json()
        out.extend(rows)
        if len(rows) < 100:
            return out
        params['page_token'] = rows[-1].get('id')
    return out

@app.route("/api/tax/report")
@require_api_key
def tax_report():
    est = datetime.now(pytz.timezone('America/New_York'))
    try:
        year = int(request.args.get('year') or est.year)
    except ValueError:
        return jsonify({"error": "year must be a number"}), 400
    if not (2020 <= year <= 2100):
        return jsonify({"error": "year out of range"}), 400
    source = request.args.get('source', 'paper')
    v = _vault()
    if source == 'live':
        if not _live_ready():
            return jsonify({"error": "The live account is not switched on yet."}), 409
        fills = _fetch_fills_conn(live_conn(), f"{year - 1}-01-01T00:00:00Z")
        if fills is None:
            return jsonify({"error": "Alpaca is not answering right now."}), 502
    else:
        sync_ledger_from_fills()
        fills = list(_fill_cache['fills'])
    rep = _tax_report(fills, year, v['tax_pct'])
    rep['source'] = 'live' if source == 'live' else 'paper'
    rep['set_aside_so_far'] = round(min(v['tax_reserved'], vault_balance()), 2) if rep['source'] == 'paper' else None
    rep['history_from'] = (str(_ledger_sync.get('first_fill') or LEDGER_HISTORY_FROM)[:10]) if rep['source'] == 'paper' else f"{year - 1}-01-01"
    return jsonify(rep)

@app.route("/api/vault/withdraw", methods=["POST"])
@require_api_key
def vault_withdraw():
    data = request.get_json() or {}
    try:
        result = vault_move(data.get('action'), data.get('amount'), data.get('note', ''))
    except ValueError as e:
        return jsonify({"error": str(e)}), 400
    label = {"take_out": "taken out of the vault", "pay_taxes": "paid out of the tax set-aside"}.get(result['action'], "moved from the vault to the trading account")
    log_scan(f"🏦 ${result['amount']:,.2f} {label} (vault now ${result['vault_balance']:,.2f}, trading ${result['trading_balance']:,.2f})")
    log_customer(f"🏦 ${result['amount']:,.2f} {label}.")
    return jsonify(result)

@app.route("/api/vault/set", methods=["POST"])
@require_api_key
def set_vault():
    data = request.get_json() or {}
    v = _vault()
    if 'trading_start' in data:
        try:
            amt = float(data['trading_start'])
        except (TypeError, ValueError):
            return jsonify({"error": "trading_start must be a number"}), 400
        if not (1000 <= amt <= 10_000_000):
            return jsonify({"error": "trading_start must be between 1,000 and 10,000,000"}), 400
        v['trading_start'] = round(amt, 2)
    if 'tax_pct' in data:
        try:
            tp = float(data['tax_pct'])
        except (TypeError, ValueError):
            return jsonify({"error": "tax_pct must be a number"}), 400
        if not (0 <= tp <= 60):
            return jsonify({"error": "tax_pct must be between 0 and 60"}), 400
        v['tax_pct'] = round(tp, 1)
    for key in ('cap_enabled', 'refill_first'):
        if key in data:
            v[key] = bool(data[key])
    save_state()
    log_scan(f"🏦 Vault settings: trading account ${v['trading_start']:,.0f}, "
             f"cap {'ON' if v['cap_enabled'] else 'off'}, refill-first {'ON' if v['refill_first'] else 'off'}")
    return jsonify({"trading_start": v['trading_start'], "cap_enabled": v['cap_enabled'],
                    "refill_first": v['refill_first'], "tax_pct": v['tax_pct'], "trading_balance": vault_trading_balance()})

@app.route("/api/storage/status")
def storage_status():
    """Is the durable (Supabase) copy of the app's state working? No secrets here."""
    return jsonify({
        "supabase_configured": _remote['enabled'],
        "loaded_from": _remote['loaded_from'],
        "saves_this_boot": _remote['saves'],
        "last_save_ok": _remote['last_ok'],
        "last_error": _remote['last_error'],
        "table": SUPABASE_TABLE if _remote['enabled'] else None,
        "pid": os.getpid(),
    })

@app.route("/api/risk/get")
def get_risk_level():
    """Current level plus every level's description and the exact rule values
    it sets, so a UI can show what choosing each one actually changes."""
    return jsonify({
        "level": engine_state.get('risk_level', 'balanced'),
        "symbol_overrides": dict(engine_state.get('symbol_risk', {})),
        "scan_list": MARKET_SCAN_LIST,
        "profiles": {
            k: {"label": v['label'], "description": v['description'],
                "rules": v['rules'], "confluence_offset": v['confluence_offset']}
            for k, v in RISK_PROFILES.items()
        },
    })

@app.route("/api/risk/set", methods=["POST"])
@require_api_key
def set_risk_level():
    data = request.get_json() or {}
    level = str(data.get('level', '')).lower()
    if level not in RISK_PROFILES:
        return jsonify({"error": f"level must be one of: {', '.join(RISK_PROFILES)}"}), 400
    previous = engine_state.get('risk_level', 'balanced')
    apply_risk_profile(level)
    save_state()
    log_scan(f"🎚️ Risk level changed: {previous} → {level} "
             f"(max {RULES['maxSharesPerStock']} shares/stock, stop {RULES['maxLossPct']}%, daily loss limit ${RULES['maxDailyLoss']})")
    log_customer(f"🎚️ Risk level set to {RISK_PROFILES[level]['label']}. {RISK_PROFILES[level]['description']}")
    return jsonify({"level": level, "rules": {k: RULES[k] for k in RISK_PROFILES[level]['rules']}})

@app.route("/api/risk/symbol", methods=["POST"])
@require_api_key
def set_symbol_risk_level():
    """Give one stock its own risk level, or clear it with level='default'.
    Takes effect immediately for that stock's open position and future buys.
    Everything account-wide (daily loss limit, bear-market buy block, no
    shorting, weekly trade cap) is unaffected."""
    data = request.get_json() or {}
    symbol = str(data.get('symbol', '')).strip().upper()
    level = str(data.get('level', '')).strip().lower()
    if not re.fullmatch(r'[A-Z]{1,6}(\.[A-Z])?', symbol):
        return jsonify({"error": "symbol must be a ticker like AAPL"}), 400
    overrides = engine_state.setdefault('symbol_risk', {})
    if level in ('default', 'account', ''):
        removed = overrides.pop(symbol, None)
        save_state()
        if removed:
            log_scan(f"🎚️ {symbol} risk override removed (was {removed}) — now follows the account level")
            log_customer(f"🎚️ {symbol} now follows your account-wide risk level again.")
        return jsonify({"symbol": symbol, "level": engine_state.get('risk_level', 'balanced'), "override": None})
    if level not in RISK_PROFILES:
        return jsonify({"error": f"level must be one of: {', '.join(RISK_PROFILES)}, or 'default'"}), 400
    if symbol not in overrides and len(overrides) >= 25:
        return jsonify({"error": "max 25 per-stock overrides"}), 400
    previous = overrides.get(symbol)
    overrides[symbol] = level
    save_state()
    prof = RISK_PROFILES[level]
    log_scan(f"🎚️ {symbol} risk override: {previous or 'account level'} → {level} "
             f"(stop {prof['rules']['maxLossPct']}%, max {prof['rules']['maxSharesPerStock']} shares)")
    log_customer(f"🎚️ {symbol} set to {prof['label']}. {prof['description']}")
    return jsonify({"symbol": symbol, "level": level, "override": level})

@app.route("/api/settings/get")
def get_settings():
    return jsonify(RULES)

@app.route("/api/settings/update", methods=["POST"])
@require_api_key
def update_settings():
    data = request.get_json()
    allowed = ['maxDailyLoss','maxDailyLossPerStock','maxTrades','maxPositionSize','maxLossPct',
               'takeProfitTarget','minConfidence','maxVolatility','minSyncScore',
               'maxSharesPerStock','takeProfitPct',
               'scaleOutTier1Pct','scaleOutTier1Frac','scaleOutTier2Pct','scaleOutTier2Frac','scaleOutTier3Pct']
    updated = {}
    for key in allowed:
        if key in data:
            RULES[key] = float(data[key])
            updated[key] = RULES[key]
    log_scan(f"⚙️ Settings updated: {updated}")
    return jsonify({"status": "updated", "rules": RULES})


# Win Rate Tracker
@app.route("/api/trades/history")
def get_trade_history():
    """Get closed orders and calculate win rate stats"""
    try:
        res = requests.get(
            f"{ALPACA_BASE_URL}/orders?status=closed&limit=100&direction=desc",
            headers=alpaca_hdrs(), timeout=10
        )
        if not res.ok:
            return jsonify({"error": "Failed to fetch orders"}), 500
        
        orders = res.json()
        
        # Filter only filled sell orders
        sells = [o for o in orders if o.get('side') == 'sell' and o.get('status') == 'filled']
        buys = {o.get('symbol'): o for o in orders if o.get('side') == 'buy' and o.get('status') == 'filled'}
        
        trades = []
        wins = 0
        losses = 0
        total_gain = 0
        total_loss = 0
        
        for sell in sells:
            symbol = sell.get('symbol')
            sell_price = float(sell.get('filled_avg_price') or 0)
            qty = float(sell.get('filled_qty') or 0)
            
            # Find matching buy
            buy = buys.get(symbol)
            if not buy:
                continue
                
            buy_price = float(buy.get('filled_avg_price') or 0)
            if not buy_price or not sell_price:
                continue
                
            pl = (sell_price - buy_price) * qty
            pct = ((sell_price - buy_price) / buy_price) * 100
            
            trade = {
                'symbol': symbol,
                'buy_price': buy_price,
                'sell_price': sell_price,
                'qty': qty,
                'pl': round(pl, 2),
                'pct': round(pct, 2),
                'win': pl > 0,
                'date': sell.get('filled_at', '')[:10] if sell.get('filled_at') else '',
            }
            trades.append(trade)
            
            if pl > 0:
                wins += 1
                total_gain += pl
            else:
                losses += 1
                total_loss += abs(pl)
        
        total_trades = wins + losses
        win_rate = round((wins / total_trades * 100), 1) if total_trades > 0 else 0
        avg_gain = round(total_gain / wins, 2) if wins > 0 else 0
        avg_loss = round(total_loss / losses, 2) if losses > 0 else 0
        reward_risk = round(avg_gain / avg_loss, 2) if avg_loss > 0 else 0
        
        return jsonify({
            'trades': trades[:50],
            'stats': {
                'total_trades': total_trades,
                'wins': wins,
                'losses': losses,
                'win_rate': win_rate,
                'avg_gain': avg_gain,
                'avg_loss': avg_loss,
                'reward_risk': reward_risk,
                'total_pl': round(total_gain - total_loss, 2),
            }
        })
    except Exception as e:
        return _safe_err(e)

# ---------------------------------------------------------------------------
# Track-record scorecard (paper account): the evidence a funded program,
# a lawyer, or you would want before any real scaling. Read-only.
# ---------------------------------------------------------------------------
def _is_crash_buy(sym, t_in):
    """True if this lot was bought by crash mode: same stock, filled within 8 hours after crash mode placed its order."""
    try:
        if not t_in:
            return False
        t = datetime.fromisoformat(str(t_in).replace("Z", "+00:00")).timestamp()
        for h in engine_state.get("crash_history", []):
            if h.get("symbol") == sym and -120 <= t - float(h.get("ts") or 0) <= 8 * 3600:
                return True
    except Exception:
        pass
    return False

def _source_of_symbol(sym, t_in=None):
    """Label a trade by the engine that made it. Crash-mode buys are matched by order (stock + time) and count as
    "Crash mode". Everything else is matched by stock: a stock on the Auto Engine's scan list counts as Auto Engine; a
    stock the congressional copy engine has bought (and the scan list doesn't hold) counts as Congress copy; anything
    else is Other / manual."""
    try:
        if _is_crash_buy(sym, t_in):
            return "Crash mode"
        if sym in MARKET_SCAN_LIST:
            return "Auto Engine"
        cong = {str(k).split("_", 1)[1] for k in congress_state.get("copied_trades", []) if "_" in str(k)}
        if sym in cong:
            return "Congress copy"
    except Exception:
        pass
    return "Other / manual"

def compute_scorecard(equity_pts, spy_pts, fills, exposure_pts=None, source_of=None):
    """equity_pts: [(date_str, equity)] oldest->newest. spy_pts: [(date_str, close)].
    fills: [{'symbol','side','qty','price','time'(ISO)}] oldest->newest.
    Pure function (no network) so it can be tested."""
    out = {"days": 0}
    pts = [(d, float(e)) for d, e in equity_pts if e and float(e) > 0]
    if len(pts) >= 2:
        eq = [e for _, e in pts]
        out["days"] = len(pts) - 1
        out["start_date"], out["end_date"] = pts[0][0], pts[-1][0]
        out["start_equity"], out["end_equity"] = round(eq[0], 2), round(eq[-1], 2)
        out["return_pct"] = round((eq[-1] / eq[0] - 1) * 100, 2)
        rets = [(eq[i] / eq[i - 1] - 1) * 100 for i in range(1, len(eq))]
        out["profitable_days_pct"] = round(100.0 * sum(1 for r in rets if r > 0) / len(rets), 1)
        out["best_day_pct"], out["worst_day_pct"] = round(max(rets), 2), round(min(rets), 2)
        peak, mdd = eq[0], 0.0
        for e in eq:
            peak = max(peak, e)
            mdd = max(mdd, (peak - e) / peak * 100)
        out["max_drawdown_pct"] = round(mdd, 2)
        months, last_eq, prev_end = {}, {}, eq[0]
        for d, e in pts:
            last_eq[d[:7]] = e
        for m in sorted(last_eq):
            months[m] = round((last_eq[m] / prev_end - 1) * 100, 2)
            prev_end = last_eq[m]
        out["monthly_pct"] = months
        spy = {d: float(c) for d, c in spy_pts if c}
        d0 = next((d for d, _ in pts if d in spy), None)
        d1 = next((d for d, _ in reversed(pts) if d in spy), None)
        if d0 and d1 and d0 != d1:
            out["spy_return_pct"] = round((spy[d1] / spy[d0] - 1) * 100, 2)
            out["vs_spy_pct"] = round(out["return_pct"] - out["spy_return_pct"], 2)
        if exposure_pts:
            # Fair benchmark: the S&P with the SAME dollars invested on the SAME days.
            exp = {d: float(v) for d, v in exposure_pts}
            pnl = 0.0
            for i in range(1, len(pts)):
                a, b = pts[i - 1][0], pts[i][0]
                if a in exp and a in spy and b in spy and spy[a]:
                    pnl += exp[a] * (spy[b] / spy[a] - 1)
            out["spy_matched_pct"] = round(pnl / eq[0] * 100, 2)
            out["vs_spy_matched_pct"] = round(out["return_pct"] - out["spy_matched_pct"], 2)
    # closed trades via FIFO matching of fills per symbol
    lots, closed = {}, []
    for f in fills:
        sym, qty, px = f["symbol"], float(f["qty"]), float(f["price"])
        if f["side"] == "buy":
            lots.setdefault(sym, []).append([qty, px, f["time"]])
        else:
            rem = qty
            while rem > 1e-9 and lots.get(sym):
                lot = lots[sym][0]
                take = min(rem, lot[0])
                closed.append({"symbol": sym, "pl": (px - lot[1]) * take, "qty": take, "notional": take * lot[1],
                               "pct": (px / lot[1] - 1) * 100 if lot[1] else 0,
                               "t_in": lot[2], "t_out": f["time"]})
                lot[0] -= take
                rem -= take
                if lot[0] <= 1e-9:
                    lots[sym].pop(0)
    t = {"closed_trades": len(closed)}
    if closed:
        wins = [c["pl"] for c in closed if c["pl"] > 0]
        losses = [-c["pl"] for c in closed if c["pl"] <= 0]
        t["win_rate_pct"] = round(100.0 * len(wins) / len(closed), 1)
        t["avg_win"] = round(sum(wins) / len(wins), 2) if wins else 0
        t["avg_loss"] = round(sum(losses) / len(losses), 2) if losses else 0
        t["profit_factor"] = round(sum(wins) / sum(losses), 2) if losses and sum(losses) > 0 else None
        t["expectancy_per_trade"] = round(sum(c["pl"] for c in closed) / len(closed), 2)
        t["total_pl"] = round(sum(c["pl"] for c in closed), 2)
        holds = []
        for c in closed:
            try:
                a = datetime.fromisoformat(c["t_in"].replace("Z", "+00:00"))
                b = datetime.fromisoformat(c["t_out"].replace("Z", "+00:00"))
                holds.append((b - a).total_seconds() / 60.0)
            except Exception:
                pass
        if holds:
            t["avg_hold_minutes"] = round(sum(holds) / len(holds))
        # Where the money is made: by holding time, entry time of day, symbol, and after costs.
        def _hb(m):
            return ("under 1 hour" if m < 60 else "1 to 4 hours" if m < 240 else "4 hours to 1 day" if m < 1440
                    else "1 to 3 days" if m < 4320 else "over 3 days")
        order_h = ["under 1 hour", "1 to 4 hours", "4 hours to 1 day", "1 to 3 days", "over 3 days"]
        try:
            from zoneinfo import ZoneInfo
            _ny = ZoneInfo("America/New_York")
        except Exception:
            try:
                import pytz as _pz
                _ny = _pz.timezone("America/New_York")
            except Exception:
                _ny = None
        def _eb(iso):
            try:
                a = datetime.fromisoformat(iso.replace("Z", "+00:00"))
                a = a.astimezone(_ny) if _ny else a - timedelta(hours=5)
                m = a.hour * 60 + a.minute
            except Exception:
                return None
            return ("before 10:30" if m < 630 else "10:30 to 12:00" if m < 720 else "12:00 to 2:00" if m < 840
                    else "2:00 to 3:00" if m < 900 else "after 3:00")
        order_e = ["before 10:30", "10:30 to 12:00", "12:00 to 2:00", "2:00 to 3:00", "after 3:00"]
        hb, eb, bysym = {}, {}, {}
        mx, ovn, wkd = {}, {}, {}
        _wk = ["Mon", "Tue", "Wed", "Thu", "Fri", "Sat", "Sun"]
        for c in closed:
            try:
                _a = datetime.fromisoformat(c["t_in"].replace("Z", "+00:00"))
                _b = datetime.fromisoformat(c["t_out"].replace("Z", "+00:00"))
                _a = _a.astimezone(_ny) if _ny else _a - timedelta(hours=5)
                _b = _b.astimezone(_ny) if _ny else _b - timedelta(hours=5)
                _hk = _hb((_b - _a).total_seconds() / 60.0)
                _ek = _eb(c["t_in"])
                if _ek:
                    r = mx.setdefault((_hk, _ek), [0, 0.0, 0]); r[0] += 1; r[1] += c["pl"]; r[2] += 1 if c["pl"] > 0 else 0
                _ok = "same day" if _a.date() == _b.date() else "held overnight or longer"
                r = ovn.setdefault(_ok, [0, 0.0, 0]); r[0] += 1; r[1] += c["pl"]; r[2] += 1 if c["pl"] > 0 else 0
                r = wkd.setdefault(_wk[_a.weekday()], [0, 0.0, 0]); r[0] += 1; r[1] += c["pl"]; r[2] += 1 if c["pl"] > 0 else 0
            except Exception:
                pass
            try:
                a = datetime.fromisoformat(c["t_in"].replace("Z", "+00:00"))
                b2 = datetime.fromisoformat(c["t_out"].replace("Z", "+00:00"))
                key = _hb((b2 - a).total_seconds() / 60.0)
            except Exception:
                key = None
            for store, k in ((hb, key), (eb, _eb(c["t_in"]))):
                if k is None:
                    continue
                r = store.setdefault(k, [0, 0.0, 0])
                r[0] += 1
                r[1] += c["pl"]
                r[2] += 1 if c["pl"] > 0 else 0
            bysym[c["symbol"]] = bysym.get(c["symbol"], 0.0) + c["pl"]
        def _rows(store, order):
            return [{"bucket": k, "trades": store[k][0], "pl": round(store[k][1], 2),
                     "win_rate_pct": round(100.0 * store[k][2] / store[k][0], 1)} for k in order if k in store]
        # Which engine's stocks made / lost the money (matched by stock; see _source_of_symbol).
        by_src = {}
        if source_of:
            for c in closed:
                try:
                    try:
                        k = source_of(c["symbol"], c.get("t_in"))
                    except TypeError:
                        k = source_of(c["symbol"])
                except Exception:
                    k = "Other / manual"
                r = by_src.setdefault(k, {"trades": 0, "pl": 0.0, "wins": 0, "gain": 0.0, "loss": 0.0})
                r["trades"] += 1; r["pl"] += c["pl"]
                if c["pl"] > 0:
                    r["wins"] += 1; r["gain"] += c["pl"]
                else:
                    r["loss"] += -c["pl"]
        src_rows = [{"bucket": k, "trades": v["trades"], "pl": round(v["pl"], 2),
                     "win_rate_pct": round(100.0 * v["wins"] / v["trades"], 1),
                     "profit_factor": (round(v["gain"] / v["loss"], 2) if v["loss"] > 0 else None),
                     "avg_per_trade": round(v["pl"] / v["trades"], 2)} for k, v in by_src.items() if v["trades"]]
        src_rows.sort(key=lambda r: -r["trades"])
        by_ver = {}
        for c in closed:
            k = _version_at(c.get("t_in")) or "before versioning began"
            r = by_ver.setdefault(k, {"trades": 0, "pl": 0.0, "wins": 0, "gain": 0.0, "loss": 0.0})
            r["trades"] += 1; r["pl"] += c["pl"]
            if c["pl"] > 0:
                r["wins"] += 1; r["gain"] += c["pl"]
            else:
                r["loss"] += -c["pl"]
        ver_rows = [{"bucket": k, "trades": v["trades"], "pl": round(v["pl"], 2),
                     "win_rate_pct": round(100.0 * v["wins"] / v["trades"], 1),
                     "profit_factor": (round(v["gain"] / v["loss"], 2) if v["loss"] > 0 else None)} for k, v in by_ver.items() if v["trades"]]
        ranked = sorted(bysym.items(), key=lambda kv: kv[1])
        notional = sum(c["notional"] for c in closed)
        tot = sum(c["pl"] for c in closed)
        t["breakdown"] = {
            "by_hold": _rows(hb, order_h), "by_entry_time": _rows(eb, order_e),
            "by_source": src_rows,
            "by_version": ver_rows,
            "hold_by_entry": [{"hold": h2, "entry": e2, "trades": v[0], "pl": round(v[1], 2),
                               "win_rate_pct": round(100.0 * v[2] / v[0], 1)}
                              for (h2, e2), v in sorted(mx.items(), key=lambda kv: (order_h.index(kv[0][0]), order_e.index(kv[0][1])))],
            "same_day_vs_overnight": _rows(ovn, ["same day", "held overnight or longer"]),
            "by_weekday": _rows(wkd, [d for d in _wk if d in wkd]),
            "best_symbols": [[k, round(v, 2)] for k, v in ranked[::-1][:5]],
            "worst_symbols": [[k, round(v, 2)] for k, v in ranked[:5]],
            "after_costs": [{"bps": bp, "net": round(tot - notional * 2 * bp / 10000.0, 2)} for bp in (0, 5, 10, 20)],
        }
    out["trades"] = t
    out["exposure"] = _exposure_summary()
    out["rule_version"] = RULE_VERSION
    # readiness checks against the targets discussed (not a prediction)
    checks = []
    def chk(name, ok, detail):
        checks.append({"name": name, "ok": ok, "detail": detail})
    chk("At least 60 trading days of history", out["days"] >= 60, f"{out['days']} days so far")
    chk("At least 30 closed trades (enough to judge)", t["closed_trades"] >= 30, f"{t['closed_trades']} closed trades")
    if "max_drawdown_pct" in out:
        chk("Worst drop under 5%", out["max_drawdown_pct"] < 5, f"{out['max_drawdown_pct']}%")
    if "vs_spy_matched_pct" in out:
        chk("Beating the S&P 500 on the same dollars invested", out["vs_spy_matched_pct"] > 0,
            f"{out['vs_spy_matched_pct']:+}% vs S&P with the same money")
    elif "vs_spy_pct" in out:
        chk("Beating the S&P 500 over the same days", out["vs_spy_pct"] > 0, f"{out['vs_spy_pct']:+}% vs S&P")
    if t.get("profit_factor") is not None:
        chk("Profit factor above 1.3 (gains / losses)", t["profit_factor"] > 1.3, str(t["profit_factor"]))
    if out.get("monthly_pct"):
        pos = sum(1 for v in out["monthly_pct"].values() if v > 0)
        chk("Most months profitable", pos > len(out["monthly_pct"]) / 2, f"{pos} of {len(out['monthly_pct'])} months")
    out["checks"] = checks
    return out


def exposure_from_fills(fills, dates):
    """Approximate dollars invested (at cost) at the end of each date, replayed from fills."""
    lots, out, i = {}, [], 0
    fs = sorted(fills, key=lambda f: f["time"])
    for d in dates:
        while i < len(fs) and fs[i]["time"][:10] <= d:
            f = fs[i]
            i += 1
            q, px = float(f["qty"]), float(f["price"])
            if f["side"] == "buy":
                lots.setdefault(f["symbol"], []).append([q, px])
            else:
                rem = q
                while rem > 1e-9 and lots.get(f["symbol"]):
                    lot = lots[f["symbol"]][0]
                    take = min(rem, lot[0])
                    lot[0] -= take
                    rem -= take
                    if lot[0] <= 1e-9:
                        lots[f["symbol"]].pop(0)
        out.append((d, sum(l[0] * l[1] for v in lots.values() for l in v)))
    return out


@app.route("/api/scorecard")
@require_api_key
def scorecard():
    """Track record of the paper account vs the S&P 500 (SPY)."""
    try:
        r = requests.get(f"{ALPACA_BASE_URL}/account/portfolio/history", headers=alpaca_hdrs(),
                         params={"period": "1A", "timeframe": "1D"}, timeout=15)
        if not r.ok:
            return jsonify({"error": "Could not read account history"}), 502
        h = r.json()
        eq_pts = []
        for ts, e in zip(h.get("timestamp") or [], h.get("equity") or []):
            if e:
                eq_pts.append((datetime.utcfromtimestamp(ts).strftime("%Y-%m-%d"), e))
        spy_pts = []
        if eq_pts:
            br = requests.get(f"{ALPACA_DATA_URL}/stocks/SPY/bars", headers=alpaca_hdrs(), timeout=15,
                              params={"timeframe": "1Day", "start": eq_pts[0][0] + "T00:00:00Z",
                                      "limit": 400, "feed": "iex"})
            if br.ok:
                spy_pts = [(b["t"][:10], b["c"]) for b in br.json().get("bars", [])]
        fills, after = [], None
        for _ in range(5):
            params = {"status": "closed", "limit": 500, "direction": "asc"}
            if after:
                params["after"] = after
            orr = requests.get(f"{ALPACA_BASE_URL}/orders", headers=alpaca_hdrs(), params=params, timeout=15)
            if not orr.ok:
                break
            batch = orr.json()
            for o in batch:
                if o.get("status") == "filled" and o.get("filled_at") and o.get("filled_avg_price"):
                    fills.append({"symbol": o["symbol"], "side": o["side"], "qty": o.get("filled_qty") or 0,
                                  "price": o["filled_avg_price"], "time": o["filled_at"]})
            if len(batch) < 500:
                break
            after = batch[-1].get("submitted_at")
        fills.sort(key=lambda f: f["time"])
        return jsonify(compute_scorecard(eq_pts, spy_pts, fills, exposure_from_fills(fills, [d for d, _ in eq_pts]), source_of=_source_of_symbol))
    except Exception as e:
        return _safe_err(e)


# ---------------------------------------------------------------------------
# Prop-firm challenge simulator (read-only). Replays the paper account's daily
# results against typical funded-trader challenge rules: a profit target, a daily
# loss limit, a maximum loss from the starting balance, a minimum number of
# trading days and a time limit. Every possible start day is tried. Daily closes
# only, so intraday swings that a real firm would catch are not seen.
def compute_propsim(eq_pts, target_pct=8.0, daily_pct=5.0, dd_pct=10.0, max_days=30, min_days=4,
                    mults=(1, 5, 10, 20, 40)):
    pts = [(d, float(e)) for d, e in eq_pts if e]
    if len(pts) < 5:
        return {"error": "Not enough history yet"}
    dates = [datetime.strptime(d, "%Y-%m-%d") for d, _ in pts]
    rets = [None] + [pts[i][1] / pts[i - 1][1] - 1.0 for i in range(1, len(pts))]
    out = {"params": {"target_pct": target_pct, "daily_loss_pct": daily_pct, "max_loss_pct": dd_pct,
                      "time_limit_days": max_days, "min_trading_days": min_days},
           "history_days": len(pts), "start_date": pts[0][0], "end_date": pts[-1][0], "scenarios": []}
    for k in mults:
        res = {"size": k, "windows": 0, "passed": 0, "failed_daily": 0, "failed_max_loss": 0, "timed_out": 0,
               "best_return_pct": None, "worst_return_pct": None, "days_to_pass": []}
        for s0 in range(0, len(pts) - 1):
            if (dates[-1] - dates[s0]).days < max_days:
                break
            bal, tdays, outcome, end_bal = 1.0, 0, None, 1.0
            for j in range(s0 + 1, len(pts)):
                if (dates[j] - dates[s0]).days > max_days:
                    break
                r = k * rets[j]
                bal *= (1.0 + r)
                tdays += 1
                end_bal = bal
                if r <= -daily_pct / 100.0:
                    outcome = "failed_daily"; break
                if bal <= 1.0 - dd_pct / 100.0:
                    outcome = "failed_max_loss"; break
                if bal >= 1.0 + target_pct / 100.0 and tdays >= min_days:
                    outcome = "passed"; res["days_to_pass"].append((dates[j] - dates[s0]).days); break
            res["windows"] += 1
            res[outcome or "timed_out"] += 1
            ret = (end_bal - 1.0) * 100.0
            res["best_return_pct"] = ret if res["best_return_pct"] is None else max(res["best_return_pct"], ret)
            res["worst_return_pct"] = ret if res["worst_return_pct"] is None else min(res["worst_return_pct"], ret)
        w = res["windows"]
        res["pass_rate_pct"] = round(100.0 * res["passed"] / w, 1) if w else None
        res["avg_days_to_pass"] = round(sum(res["days_to_pass"]) / len(res["days_to_pass"]), 1) if res["days_to_pass"] else None
        del res["days_to_pass"]
        for key in ("best_return_pct", "worst_return_pct"):
            if res[key] is not None:
                res[key] = round(res[key], 2)
        out["scenarios"].append(res)
    return out

@app.route("/api/propsim")
@require_api_key
def propsim():
    """Would the paper account have passed a typical funded-trader challenge?"""
    try:
        def _f(name, default, lo, hi):
            try:
                v = float(request.args.get(name, default))
            except Exception:
                v = default
            return max(lo, min(hi, v))
        r = requests.get(f"{ALPACA_BASE_URL}/account/portfolio/history", headers=alpaca_hdrs(),
                         params={"period": "1A", "timeframe": "1D"}, timeout=15)
        if not r.ok:
            return jsonify({"error": "Could not read account history"}), 502
        h = r.json()
        eq_pts = []
        for ts, e in zip(h.get("timestamp") or [], h.get("equity") or []):
            if e:
                eq_pts.append((datetime.utcfromtimestamp(ts).strftime("%Y-%m-%d"), e))
        return jsonify(compute_propsim(eq_pts, target_pct=_f("target", 8, 1, 50), daily_pct=_f("daily", 5, 0.5, 20),
                                       dd_pct=_f("maxloss", 10, 1, 50), max_days=int(_f("days", 30, 5, 180)),
                                       min_days=int(_f("mindays", 4, 0, 30))))
    except Exception as e:
        return _safe_err(e)

# ---------------------------------------------------------------------------
# Backtester (read-only; sends no orders). Replays the TECHNICAL rules on
# daily bars. Sentiment and AI signals cannot be replayed historically, so
# they are not included -- results show what the chart-based rules alone do.
# ---------------------------------------------------------------------------
def _bt_sma(vals, n):
    return sum(vals[-n:]) / n if len(vals) >= n else None

def _bt_rsi(closes, n=14):
    if len(closes) < n + 1:
        return None
    g = [max(closes[i] - closes[i - 1], 0) for i in range(1, len(closes))][-n:]
    l = [max(closes[i - 1] - closes[i], 0) for i in range(1, len(closes))][-n:]
    ag, al = sum(g) / n, sum(l) / n
    return 100.0 if al == 0 else 100 - 100 / (1 + ag / al)

def _bt_ha_red(v, j, n=1):
    """True if the last n Heikin-Ashi candles ending at index j are all red (HA close below HA open).
    HA close = (o+h+l+c)/4; HA open = average of the previous HA open and close. Seeded 60 bars back."""
    lo = max(0, j - 60)
    ha_o = ha_c = None
    reds = []
    for k in range(lo, j + 1):
        b = v[k]
        c = (b["o"] + b["h"] + b["l"] + b["c"]) / 4.0
        o = (b["o"] + b["c"]) / 2.0 if ha_o is None else (ha_o + ha_c) / 2.0
        ha_o, ha_c = o, c
        reds.append(c < o)
    return len(reds) >= n and all(reds[-n:])

def run_backtest(bars, strategy="technical", min_signals=3, capital=1000.0, max_invested=250.0,
                 max_position=100.0, max_price=100.0, stop_pct=4.0, max_hold_days=10,
                 daily_loss=10.0, slippage_pct=0.05, use_regime=True, regime_buffer_pct=0.0,
                 breaker_pct=None, breaker_pause_days=10, min_hold_days=0, ha_exit=0,
                 shorts=False, short_below_pct=0.0, bear_frac=0.0, bear_min_signals=3):
    """bars: {symbol: [{'d','o','h','l','c','v'}...]} oldest->newest; must include 'SPY'.
    Signals use data through the close of day t; orders fill at the open of day t+1.
    shorts=True mirrors the rules for selling short: it only opens shorts while the S&P is at least short_below_pct under its
    20-day average, uses the mirrored signals (price under its 20-day average, RSI 30-60, high volume), covers when the price
    closes back above its 20-day average, and the stop-loss sits above the entry. Borrow fees are not modelled.
    bear_frac > 0 lets it buy while the S&P is under its 20-day average at that fraction of normal size, and only when bear_min_signals agree.
    Returns {'equity': [(date, equity)], 'trades': [...], 'spy': [(date, close)]}. Pure function."""
    spy = bars.get("SPY") or []
    dates = [b["d"] for b in spy]
    idx = {s: {b["d"]: i for i, b in enumerate(v)} for s, v in bars.items()}
    # Price lists built once; every indicator only looks at the last 60 values, so each day uses a short window (same results, far faster on long histories).
    _cl = {s: [b["c"] for b in v] for s, v in bars.items()}
    _vl = {s: [b["v"] for b in v] for s, v in bars.items()}
    cash, held, pending_buy, pending_sell = float(capital), {}, [], set()
    equity, trades, exposure = [], [], []
    slip = slippage_pct / 100.0
    prev_eq = capital
    peak, halted_until, trips = float(capital), -1, 0
    buy_scale = 1.0
    for di, d in enumerate(dates):
        # 1. fills at today's open (orders queued yesterday)
        for sym in list(pending_sell):
            if sym in held and d in idx.get(sym, {}):
                b = bars[sym][idx[sym][d]]
                pos = held.pop(sym)
                if pos.get("short"):
                    px = b["o"] * (1 + slip)          # buy to cover
                    cash -= pos["qty"] * px
                else:
                    px = b["o"] * (1 - slip)
                    cash += pos["qty"] * px
                trades.append({"symbol": sym, "qty": pos["qty"], "entry": pos["entry"], "exit": px,
                               "entry_d": pos["d"], "exit_d": d, "why": "signal", "short": bool(pos.get("short"))})
        pending_sell = set()
        for sym in pending_buy:
            if sym in held or d not in idx.get(sym, {}):
                continue
            b = bars[sym][idx[sym][d]]
            px = b["o"] * ((1 - slip) if shorts else (1 + slip))
            invested = sum(p["qty"] * p["entry"] for p in held.values())
            budget = min(max_position * buy_scale, max_invested - invested, cash)
            qty = int(budget // px) if px > 0 else 0
            if qty >= 1 and px <= max_price * 1.05:
                if shorts:
                    cash += qty * px                  # short sale proceeds
                else:
                    cash -= qty * px
                held[sym] = {"qty": qty, "entry": px, "d": d, "i": di, "short": bool(shorts)}
        pending_buy = []
        # 2. stop-loss during the day
        for sym in list(held):
            if d not in idx.get(sym, {}):
                continue
            b = bars[sym][idx[sym][d]]
            pos = held[sym]
            if pos.get("short"):
                stop = pos["entry"] * (1 + stop_pct / 100.0)
                if b["o"] >= stop:
                    px = b["o"]
                elif b["h"] >= stop:
                    px = stop
                else:
                    continue
                held.pop(sym)
                cash -= pos["qty"] * px
            else:
                stop = pos["entry"] * (1 - stop_pct / 100.0)
                if b["o"] <= stop:
                    px = b["o"]
                elif b["l"] <= stop:
                    px = stop
                else:
                    continue
                held.pop(sym)
                cash += pos["qty"] * px
            trades.append({"symbol": sym, "qty": pos["qty"], "entry": pos["entry"], "exit": px,
                           "entry_d": pos["d"], "exit_d": d, "why": "stop", "short": bool(pos.get("short"))})
        # 3. mark to market at the close
        eq, gross = cash, 0.0
        for sym, pos in held.items():
            j = idx.get(sym, {}).get(d)
            mv = pos["qty"] * (bars[sym][j]["c"] if j is not None else pos["entry"])
            gross += mv
            eq += -mv if pos.get("short") else mv
        equity.append((d, eq))
        exposure.append((d, gross))
        day_pl = eq - prev_eq
        prev_eq = eq
        if breaker_pct and di >= halted_until:
            peak = max(peak, eq)
            if eq < peak * (1 - breaker_pct / 100.0):
                trips += 1
                halted_until = di + breaker_pause_days   # manual-reset stand-in: pause new buys
                peak = eq
        # 4. signals at the close -> orders for tomorrow
        spy_closes = _cl["SPY"][max(0, di - 59):di + 1]
        sma_spy = _bt_sma(spy_closes, 20)
        if use_regime:
            bull = sma_spy is not None and spy_closes[-1] > sma_spy * (1 - regime_buffer_pct / 100.0)
        else:
            bull = True
        for sym, pos in held.items():
            j = idx.get(sym, {}).get(d)
            if j is None:
                continue
            closes = _cl[sym][max(0, j - 59):j + 1]
            held_days = di - pos["i"]
            if strategy == "mean_reversion":
                r = _bt_rsi(closes)
                if (r is not None and r > 50) or held_days >= 5:
                    pending_sell.add(sym)
            else:
                sm = _bt_sma(closes, 20)
                # swing style: the trend-break exit only counts after min_hold_days (stop-loss still works any day)
                if pos.get("short"):
                    brk = sm is not None and closes[-1] > sm       # price back above its 20-day average: cover
                else:
                    brk = _bt_ha_red(bars[sym], j, ha_exit) if ha_exit else (sm is not None and closes[-1] < sm)
                if (brk and held_days >= min_hold_days) or held_days >= max_hold_days:
                    pending_sell.add(sym)
        if shorts:
            allowed = sma_spy is not None and spy_closes[-1] < sma_spy * (1 - short_below_pct / 100.0)
        else:
            allowed = bull or bear_frac > 0
        buy_scale = 1.0 if (bull or shorts) else bear_frac
        need = min_signals if (bull or shorts) else max(min_signals, bear_min_signals)
        if not allowed or day_pl <= -daily_loss or di < 55 or di < halted_until:
            continue
        cands = []
        for sym, v in bars.items():
            if sym == "SPY" or sym in held:
                continue
            j = idx[sym].get(d)
            if j is None or j < 50:
                continue
            closes = _cl[sym][max(0, j - 59):j + 1]
            vols = _vl[sym][max(0, j - 59):j + 1]
            price = closes[-1]
            if price < 5 or price > max_price:
                continue
            sm20, r = _bt_sma(closes, 20), _bt_rsi(closes)
            if strategy == "mean_reversion":
                sm50 = _bt_sma(closes, 50)
                if r is not None and r < 30 and sm50 and price > sm50 * 0.9:
                    cands.append((r, sym))
            elif strategy == "rel_strength":
                # buy the strongest: above its 20- and 50-day averages and beating the S&P's 60-day gain by 5+ points
                sm50, c_all, s_all = _bt_sma(closes, 50), _cl[sym], _cl["SPY"]
                if sm20 and sm50 and price > sm20 and price > sm50 and j >= 60 and di >= 60 and c_all[j - 60] > 0 and s_all[di - 60] > 0:
                    ex = (c_all[j] / c_all[j - 60] - 1.0) - (s_all[di] / s_all[di - 60] - 1.0)
                    if ex > 0.05:
                        cands.append((-ex, sym))
            elif strategy == "breakout":
                # buy a close above the highest close of the previous 252 days, on 1.2x average volume
                c_all = _cl[sym]
                av = _bt_sma(vols[:-1], 20)
                if j >= 252 and av and vols[-1] > 1.2 * av and price > max(c_all[j - 252:j]):
                    cands.append((-(vols[-1] / av), sym))
            else:
                av = _bt_sma(vols[:-1], 20)
                if shorts:
                    sig = [price < sm20 if sm20 else False,
                           r is not None and 30 <= r <= 60,
                           bool(av) and vols[-1] > 1.2 * av]
                else:
                    sig = [price > sm20 if sm20 else False,
                           r is not None and 40 <= r <= 70,
                           bool(av) and vols[-1] > 1.2 * av]
                n = sum(sig)
                if n >= need:
                    cands.append((-n, sym))
        cands.sort()
        invested = sum(p["qty"] * p["entry"] for p in held.values())
        slots = int(max(0, max_invested - invested) // max_position)
        pending_buy = [sym for _, sym in cands[:slots]]
    return {"equity": equity, "trades": trades, "exposure": exposure, "breaker_trips": trips,
            "spy": [(b["d"], b["c"]) for b in spy]}


def summarize_backtest(res, split_frac=0.7):
    """Full period plus in-sample / out-of-sample halves, using the scorecard math."""
    eq, tr, spy, ex = res["equity"], res["trades"], res["spy"], res.get("exposure")
    def fills_for(trs):
        f = []
        for t in trs:
            f.append({"symbol": t["symbol"], "side": "buy", "qty": t["qty"], "price": t["entry"], "time": t["entry_d"] + "T14:30:00Z"})
            f.append({"symbol": t["symbol"], "side": "sell", "qty": t["qty"], "price": t["exit"], "time": t["exit_d"] + "T14:31:00Z"})
        f.sort(key=lambda x: x["time"])
        return f
    out = {"full": compute_scorecard(eq, spy, fills_for(tr), ex)}
    if len(eq) > 40:
        k = int(len(eq) * split_frac)
        cut = eq[k - 1][0]
        out["in_sample"] = compute_scorecard(eq[:k], spy, fills_for([t for t in tr if t["exit_d"] <= cut]), ex)
        out["out_of_sample"] = compute_scorecard(eq[k - 1:], spy, fills_for([t for t in tr if t["exit_d"] > cut]), ex)
        out["split_date"] = cut
    return out


def _fills_for_trades(trs):
    f = []
    for t in trs:
        # A short trade earns entry - exit. The scorecard works on buy-then-sell pairs, so for shorts the prices are swapped
        # (the scorecard sees buy at the cover price, sell at the short price): same profit, same dates, same hold time.
        b_px, s_px = (t["exit"], t["entry"]) if t.get("short") else (t["entry"], t["exit"])
        f.append({"symbol": t["symbol"], "side": "buy", "qty": t["qty"], "price": b_px, "time": t["entry_d"] + "T14:30:00Z"})
        f.append({"symbol": t["symbol"], "side": "sell", "qty": t["qty"], "price": s_px, "time": t["exit_d"] + "T14:31:00Z"})
    f.sort(key=lambda x: x["time"])
    return f


def slice_summaries(res, n=5, skip=60):
    """Split the run (after the indicator warm-up) into n consecutive time slices and score each."""
    eq, tr, spy, ex = res["equity"][skip:], res["trades"], res["spy"], res.get("exposure")
    out, m = [], len(eq)
    for i in range(n):
        a, b = (i * (m - 1)) // n, ((i + 1) * (m - 1)) // n
        seg = eq[a:b + 1]
        if len(seg) < 3:
            continue
        d0, d1 = seg[0][0], seg[-1][0]
        trs = [t for t in tr if d0 < t["exit_d"] <= d1]
        sc = compute_scorecard(seg, spy, _fills_for_trades(trs), ex)
        t = sc.get("trades", {})
        out.append({"start": d0, "end": d1, "return_pct": sc.get("return_pct"),
                    "spy_matched_pct": sc.get("spy_matched_pct"), "vs_spy_matched_pct": sc.get("vs_spy_matched_pct"),
                    "max_drawdown_pct": sc.get("max_drawdown_pct"), "trades": t.get("closed_trades", 0),
                    "profit_factor": t.get("profit_factor")})
    return out


def robustness_report(bars, label, **kw):
    syms = sorted(k for k in bars if k != "SPY")
    halves = {"A": syms[0::2], "B": syms[1::2]}
    res = run_backtest(bars, **kw)
    slices = slice_summaries(res)
    full = compute_scorecard(res["equity"][60:], res["spy"], _fills_for_trades(res["trades"]), res.get("exposure"))
    rep = {"name": label, "slices": slices, "breaker_trips": res.get("breaker_trips", 0),
           "full": {k: full.get(k) for k in ("return_pct", "spy_matched_pct", "vs_spy_matched_pct", "max_drawdown_pct")},
           "full_trades": full.get("trades", {}), "halves": {}}
    for name, ss in halves.items():
        sub = {k: bars[k] for k in ss}
        sub["SPY"] = bars["SPY"]
        r2 = run_backtest(sub, **kw)
        sc = compute_scorecard(r2["equity"][60:], r2["spy"], _fills_for_trades(r2["trades"]), r2.get("exposure"))
        rep["halves"][name] = {"stocks": len(ss), "return_pct": sc.get("return_pct"),
                               "vs_spy_matched_pct": sc.get("vs_spy_matched_pct"),
                               "profit_factor": sc.get("trades", {}).get("profit_factor"),
                               "trades": sc.get("trades", {}).get("closed_trades", 0)}
    pos = sum(1 for s_ in slices if (s_["return_pct"] or 0) > 0)
    beat = sum(1 for s_ in slices if (s_["vs_spy_matched_pct"] or 0) > 0)
    rep["summary"] = {"slices": len(slices), "positive_slices": pos, "beat_sp_slices": beat,
                      "both_halves_positive": all((h["return_pct"] or 0) > 0 for h in rep["halves"].values())}
    return rep


_bt_cache = {"ts": 0, "bars": None}

_bt_lock = threading.Lock()

def _bt_fetch_one(sym, start):
    """Downloads one symbol's daily bars. Returns (symbol, bars or None)."""
    try:
        r = requests.get(f"{ALPACA_DATA_URL}/stocks/{sym}/bars", headers=alpaca_hdrs(), timeout=20,
                         params={"timeframe": "1Day", "start": start, "limit": 1000, "feed": "iex",
                                 "adjustment": "split"})
        if r.ok:
            return sym, [{"d": b["t"][:10], "o": b["o"], "h": b["h"], "l": b["l"], "c": b["c"], "v": b["v"]}
                         for b in r.json().get("bars", [])]
    except Exception as e:
        logger.warning(f"backtest bars {sym}: {e}")
    return sym, None

def _bt_load_bars(years=2):
    """Price history for every scan-list stock + SPY. Downloads in parallel (the old one-by-one loop took longer than
    the server's request timeout once the list grew) and only ONE request downloads at a time: the others wait and
    then reuse the one-hour cache."""
    if _bt_cache["bars"] and time.time() - _bt_cache["ts"] < 3600:
        return _bt_cache["bars"]
    with _bt_lock:
        if _bt_cache["bars"] and time.time() - _bt_cache["ts"] < 3600:
            return _bt_cache["bars"]
        start = (datetime.utcnow() - timedelta(days=int(365 * years) + 10)).strftime("%Y-%m-%dT00:00:00Z")
        syms = sorted(set(MARKET_SCAN_LIST + ["SPY"]))
        out = {}
        with ThreadPoolExecutor(max_workers=8) as ex:
            for sym, bars in ex.map(lambda x: _bt_fetch_one(x, start), syms):
                if bars is not None:
                    out[sym] = bars
        if out.get("SPY"):
            _bt_cache["ts"], _bt_cache["bars"] = time.time(), out
        return out


@app.route("/api/backtest/robust")
@require_api_key
def backtest_robust_route():
    """Read-only stability test of the candidate rules: 5 time slices, 2 stock halves, 5% breaker."""
    try:
        bars = _bt_load_bars(2)
        if not bars.get("SPY") or len(bars["SPY"]) < 150:
            return jsonify({"error": "Not enough price history returned"}), 502
        reports = [
            robustness_report(bars, "2 of 3 signals agree · strict market filter", strategy="technical", min_signals=2),
            robustness_report(bars, "2 of 3 signals agree · strict filter + 5% circuit breaker (pause new buys 10 trading days after a trip)",
                              strategy="technical", min_signals=2, breaker_pct=5.0),
            robustness_report(bars, "All 3 signals agree · strict market filter (for comparison)", strategy="technical", min_signals=3),
        ]
        return jsonify({"days": len(bars["SPY"]), "reports": reports,
                        "notes": ["Time slices are consecutive and equal in length; a rule should be positive in most of them, not just overall.",
                                  "Stock halves split the 24 stocks into two lists; a real rule should work on both.",
                                  "Technical rules only; sentiment and AI cannot be replayed on past data."]})
    except Exception as e:
        return _safe_err(e)


@app.route("/api/backtest/swing")
@require_api_key
def backtest_swing_route():
    """Read-only: does holding longer (swing style) beat the current exits? Same stability tests as /robust."""
    try:
        bars = _bt_load_bars(2)
        if not bars.get("SPY") or len(bars["SPY"]) < 150:
            return jsonify({"error": "Not enough price history returned"}), 502
        reports = [
            robustness_report(bars, "Current style: 2 of 3 signals · strict filter · sells on a trend break any day (max 10 days)",
                              strategy="technical", min_signals=2),
            robustness_report(bars, "Swing style A: same buys, but no trend-break sell before 3 days (stop-loss still active, max 10 days)",
                              strategy="technical", min_signals=2, min_hold_days=3),
            robustness_report(bars, "Swing style B: same buys, no trend-break sell before 5 days, up to 20 days",
                              strategy="technical", min_signals=2, min_hold_days=5, max_hold_days=20),
        ]
        return jsonify({"days": len(bars["SPY"]), "reports": reports,
                        "notes": ["Swing styles keep the same buy rules and the same 4% stop-loss; only the sell timing changes.",
                                  "Technical rules only; sentiment and AI sells cannot be replayed on past data, and the live engine's AI sells are what cut many trades short.",
                                  "Orders fill at the next day's open with 0.05% slippage per side; cash-account settlement delays are ignored."]})
    except Exception as e:
        return _safe_err(e)



@app.route("/api/backtest/dips")
@require_api_key
def backtest_dips_route():
    """Read-only: would BUYING WEAKNESS (sharp dips, even while the S&P is falling) have beaten the current
    trend-following rules? Pass ?v=0..4 to run one variant per request (keeps each request short)."""
    try:
        bars = _bt_load_bars(2)
        if not bars.get("SPY") or len(bars["SPY"]) < 150:
            return jsonify({"error": "Not enough price history returned"}), 502
        variants = [
            ("Current style: 2 of 3 signals · strict market filter (no buys while the S&P is falling)", dict(strategy="technical", min_signals=2)),
            ("Buy-the-dip A: sharp dips (RSI under 30), but only while the S&P is above its 20-day average", dict(strategy="mean_reversion")),
            ("Buy-the-dip B: same dips, market filter OFF (buys through sell-offs and crashes)", dict(strategy="mean_reversion", use_regime=False)),
            ("Buy-the-dip C: filter OFF + 5% circuit breaker (pauses buying 10 days after a 5% account drop)", dict(strategy="mean_reversion", use_regime=False, breaker_pct=5.0)),
            ("Buy-the-dip D: filter OFF + wider 7% stop (dips often keep falling before they bounce)", dict(strategy="mean_reversion", use_regime=False, stop_pct=7.0)),
        ]
        v = request.args.get("v")
        if v is not None:
            i = int(v)
            if not 0 <= i < len(variants):
                return jsonify({"error": "bad variant"}), 400
            reports = [robustness_report(bars, variants[i][0], **variants[i][1])]
        else:
            reports = [robustness_report(bars, n, **kw) for n, kw in variants]
        return jsonify({"days": len(bars["SPY"]), "reports": reports,
                        "notes": ["A dip is a stock with RSI under 30 that is still above 90% of its 50-day average; it sells when RSI recovers above 50 or after 5 days.",
                                  "Technical rules only; sentiment and AI signals cannot be replayed on past data.",
                                  "Orders fill at the next day's open with 0.05% slippage per side; cash-account settlement delays are ignored.",
                                  "The 2 years of history include the April 2025 sell-off, so the 'filter OFF' rows show what buying through a crash actually did."]})
    except Exception as e:
        return _safe_err(e)


# ---- Inverse-ETF test: would holding SH / PSQ while the S&P is in a downtrend have made money? ----
_inv_cache = {}
def _inv_fetch(sym, start):
    out, token = [], None
    for _ in range(5):
        params = {"timeframe": "1Day", "start": start, "limit": 10000, "feed": "iex", "adjustment": "split"}
        if token:
            params["page_token"] = token
        r = requests.get(f"{ALPACA_DATA_URL}/stocks/{sym}/bars", headers=alpaca_hdrs(), timeout=20, params=params)
        if not r.ok:
            break
        j = r.json()
        out += [{"d": b["t"][:10], "o": b["o"], "c": b["c"]} for b in (j.get("bars") or [])]
        token = j.get("next_page_token")
        if not token:
            break
    return out

def inverse_backtest(spy, held, below_pct=0.0, capital=1000.0, slip_pct=0.05):
    """Pure. spy: [{'d','o','c'}] oldest->newest. held: {symbol: bars} to hold in equal parts while ON.
    ON when SPY's close is at least below_pct% under its 20-day average (signal at the close, fill at the next open);
    OFF (cash) when it is back above the average. Returns daily equity and trade count."""
    syms = list(held)
    idx = {sym: {b["d"]: b for b in bars} for sym, bars in held.items()}
    closes = [b["c"] for b in spy]
    cash, pos, on, trades, eq = float(capital), {}, False, 0, []
    slip = slip_pct / 100.0
    want_next = False
    for i, b in enumerate(spy):
        d = b["d"]
        if want_next != on:                         # act at today's open on yesterday's signal
            if want_next:
                part = cash / len(syms)
                for sym in syms:
                    bar = idx[sym].get(d)
                    if bar and part > 0:
                        px = bar["o"] * (1 + slip)
                        pos[sym] = part / px; cash -= part
                trades += 1
            else:
                for sym, q in list(pos.items()):
                    bar = idx[sym].get(d)
                    if bar:
                        cash += q * bar["o"] * (1 - slip)
                        pos.pop(sym)
                trades += 1
            on = want_next
        val = cash + sum(q * (idx[sym].get(d) or {"c": 0})["c"] for sym, q in pos.items())
        if pos and any(sym not in idx or d not in idx[sym] for sym in pos):
            val = eq[-1][1] if eq else capital      # missing bar: carry yesterday's value
        eq.append((d, val))
        if i >= 19:
            sma = sum(closes[i - 19:i + 1]) / 20
            want_next = (sma - closes[i]) / sma * 100 >= below_pct and closes[i] < sma
    return {"equity": eq, "trades": trades}

def _inv_stats(eq, spy_closes_by_date):
    vals = [v for _, v in eq]
    peak, dd = vals[0], 0.0
    for v in vals:
        peak = max(peak, v); dd = max(dd, (peak - v) / peak * 100)
    ret = (vals[-1] / vals[0] - 1) * 100
    d0, d1 = eq[0][0], eq[-1][0]
    spy_ret = (spy_closes_by_date[d1] / spy_closes_by_date[d0] - 1) * 100
    return round(ret, 2), round(dd, 2), round(spy_ret, 2)

@app.route("/api/backtest/inverse")
@require_api_key
def backtest_inverse_route():
    """Read-only. ?v=0..3 runs one variant; ?years=2 or 4 (default 2)."""
    try:
        years = 4 if request.args.get("years") == "4" else 2
        key = years
        c = _inv_cache.get(key)
        if not c or time.time() - c["ts"] > 3600:
            start = (datetime.utcnow() - timedelta(days=int(365 * years) + 10)).strftime("%Y-%m-%dT00:00:00Z")
            data = {}
            with ThreadPoolExecutor(max_workers=3) as ex:
                for sym, bars in zip(("SPY", "SH", "PSQ"), ex.map(lambda x: _inv_fetch(x, start), ("SPY", "SH", "PSQ"))):
                    data[sym] = bars
            if len(data["SPY"]) < 150 or len(data["SH"]) < 150:
                return jsonify({"error": "Not enough price history returned"}), 502
            c = _inv_cache[key] = {"ts": time.time(), "data": data}
        data = c["data"]
        spy = data["SPY"]
        common = set(b["d"] for b in spy) & set(b["d"] for b in data["SH"]) & set(b["d"] for b in data["PSQ"])
        spy = [b for b in spy if b["d"] in common]
        sh = [b for b in data["SH"] if b["d"] in common]; psq = [b for b in data["PSQ"] if b["d"] in common]
        variants = [
            ("A: hold SH (−1× the S&P) whenever the S&P is under its 20-day average", {"SH": sh}, 0.0),
            ("B: hold SH only in a real sell-off (S&P at least 3% under its 20-day average)", {"SH": sh}, 3.0),
            ("C: hold PSQ (−1× the Nasdaq) whenever the S&P is under its 20-day average", {"PSQ": psq}, 0.0),
            ("D: hold half SH and half PSQ whenever the S&P is under its 20-day average", {"SH": sh, "PSQ": psq}, 0.0),
        ]
        v = request.args.get("v")
        sel = [variants[int(v)]] if v is not None and 0 <= int(v) < len(variants) else variants
        spyc = {b["d"]: b["c"] for b in spy}
        reports = []
        for name, held, below in sel:
            res = inverse_backtest(spy, held, below)
            eq = res["equity"]
            ret, dd, spy_ret = _inv_stats(eq, spyc)
            n = len(eq); step = n // 5
            slices = []
            for k in range(5):
                part = eq[k * step:(k + 1) * step + (1 if k < 4 else 0)] if k < 4 else eq[k * step:]
                if len(part) < 2:
                    continue
                r2, _, s2 = _inv_stats(part, spyc)
                slices.append({"start": part[0][0], "end": part[-1][0], "return_pct": r2, "spy_pct": s2})
            reports.append({"name": name, "return_pct": ret, "spy_pct": spy_ret, "max_drawdown_pct": dd,
                            "switches": res["trades"], "days": n, "slices": slices,
                            "positive_slices": sum(1 for x in slices if x["return_pct"] > 0)})
        return jsonify({"years": years, "reports": reports,
                        "notes": ["Holding rule uses the S&P's own 20-day average, the same line the engine uses for its market filter.",
                                  "Signals use the close; orders fill at the next day's open with 0.05% slippage per side. Cash earns nothing.",
                                  "SH and PSQ lose value over time in choppy markets; this test counts that. 'S&P' is simply buying and holding SPY over the same dates."]})
    except Exception as e:
        return _safe_err(e)


@app.route("/api/backtest/ha")
@require_api_key
def backtest_ha_route():
    """Read-only: would selling when Heikin-Ashi candles turn red beat the current trend-break exit? ?v=0..3, one per request."""
    try:
        bars = _bt_load_bars(2)
        if not bars.get("SPY") or len(bars["SPY"]) < 150:
            return jsonify({"error": "Not enough price history returned"}), 502
        variants = [
            ("Current exit: sell when the price closes under its 20-day average (2 of 3 signals buys, 4% stop)", dict(strategy="technical", min_signals=2)),
            ("Heikin-Ashi exit: sell after 1 red Heikin-Ashi candle", dict(strategy="technical", min_signals=2, ha_exit=1)),
            ("Heikin-Ashi exit: sell after 2 red candles in a row", dict(strategy="technical", min_signals=2, ha_exit=2)),
            ("Heikin-Ashi exit: 2 red candles in a row, but not before day 3", dict(strategy="technical", min_signals=2, ha_exit=2, min_hold_days=3)),
        ]
        v = request.args.get("v")
        sel = [variants[int(v)]] if v is not None and 0 <= int(v) < len(variants) else variants
        reports = [robustness_report(bars, n, **kw) for n, kw in sel]
        return jsonify({"days": len(bars["SPY"]), "reports": reports,
                        "notes": ["Only the sell rule changes; the buy rules, 4% stop-loss and 10-day maximum hold are the same in every row.",
                                  "Heikin-Ashi candles are calculated from averages, so an exit signal comes after the move has started.",
                                  "Technical rules only; sentiment and AI sells cannot be replayed on past data.",
                                  "Orders fill at the next day's open with 0.05% slippage per side; cash-account settlement delays are ignored."]})
    except Exception as e:
        return _safe_err(e)


def regime_labels(spy_bars, band_pct=1.0):
    """Pure. Labels each date by where the S&P closed against its own 20-day average:
    'up' (more than band_pct above), 'down' (more than band_pct below), 'chop' (within the band).
    The first 19 days have no average and get no label."""
    closes = [b["c"] for b in spy_bars]
    out = {}
    for i, b in enumerate(spy_bars):
        sm = _bt_sma(closes[:i + 1], 20)
        if sm is None or sm <= 0:
            continue
        gap = (closes[i] / sm - 1.0) * 100.0
        out[b["d"]] = "up" if gap > band_pct else ("down" if gap < -band_pct else "chop")
    return out


def regime_split(equity, spy_bars, labels, min_active=10, beat_spy=True):
    """Pure. equity: [(date, value)]. Each day's % change is credited to the regime the S&P was in at the PREVIOUS close
    (the regime the strategy could actually see when it decided). Returns per-regime days, active days, summed daily %,
    the S&P's summed daily % on the same days, a gain-days / loss-days profit factor and a PASS / FAIL / IDLE verdict.
    beat_spy=False drops the 'must beat the S&P on those days' condition (used where the S&P usually rebounds after the signal)."""
    spyc = {b["d"]: b["c"] for b in spy_bars}
    out = {k: {"days": 0, "active_days": 0, "ret_pct": 0.0, "spy_pct": 0.0, "_g": 0.0, "_l": 0.0} for k in ("up", "down", "chop")}
    for i in range(1, len(equity)):
        d0, e0 = equity[i - 1]
        d1, e1 = equity[i]
        lab = labels.get(d0)
        if lab is None or e0 <= 0:
            continue
        r = (e1 - e0) / e0 * 100.0
        sp = 0.0
        if d0 in spyc and d1 in spyc and spyc[d0] > 0:
            sp = (spyc[d1] / spyc[d0] - 1.0) * 100.0
        o = out[lab]
        o["days"] += 1
        o["ret_pct"] += r
        o["spy_pct"] += sp
        if abs(r) > 1e-9:
            o["active_days"] += 1
            if r > 0:
                o["_g"] += r
            else:
                o["_l"] += -r
    for o in out.values():
        o["profit_factor"] = round(o["_g"] / o["_l"], 2) if o["_l"] > 0 else None
        if o["active_days"] < min_active:
            o["verdict"] = "IDLE"
        else:
            pf_ok = o["profit_factor"] is None or o["profit_factor"] >= 1.3
            o["verdict"] = "PASS" if (o["ret_pct"] > 0 and pf_ok and (not beat_spy or o["ret_pct"] > o["spy_pct"])) else "FAIL"
        o["ret_pct"] = round(o["ret_pct"], 2)
        o["spy_pct"] = round(o["spy_pct"], 2)
        del o["_g"], o["_l"]
    return out


@app.route("/api/backtest/regimes")
@require_api_key
def backtest_regimes_route():
    """Read-only: how does each strategy do in rising, falling and choppy markets? ?v=0..5, one per request.
    Research only: sends no orders and changes no settings."""
    try:
        v = request.args.get("v")
        names = [
            "Trend rules (3 of 3 signals), market filter ON (today's rules)",
            "Trend rules (3 of 3 signals), market filter OFF (also buys in down-trends)",
            "Buy-the-dip, only while the S&P is above its 20-day average",
            "Buy-the-dip, market filter OFF (buys through sell-offs)",
            "Short selling while the S&P is under its 20-day average (paper research only)",
            "Hold SH (inverse S&P ETF) while the S&P is under its 20-day average",
        ]
        i = int(v) if v is not None else 0
        if not 0 <= i < len(names):
            return jsonify({"error": "bad variant"}), 400
        if i <= 4:
            bars = _bt_load_bars(2)
            if not bars.get("SPY") or len(bars["SPY"]) < 150:
                return jsonify({"error": "Not enough price history returned"}), 502
            kws = [dict(strategy="technical", min_signals=3),
                   dict(strategy="technical", min_signals=3, use_regime=False),
                   dict(strategy="mean_reversion"),
                   dict(strategy="mean_reversion", use_regime=False),
                   dict(strategy="technical", min_signals=2, shorts=True)]
            res = run_backtest(bars, **kws[i])
            spy_bars, eq = bars["SPY"], res["equity"][55:]
        else:
            c = _inv_cache.get(2)
            if not c or time.time() - c["ts"] > 3600:
                start = (datetime.utcnow() - timedelta(days=int(365 * 2) + 10)).strftime("%Y-%m-%dT00:00:00Z")
                data = {}
                with ThreadPoolExecutor(max_workers=3) as ex:
                    for sym, b in zip(("SPY", "SH", "PSQ"), ex.map(lambda x: _inv_fetch(x, start), ("SPY", "SH", "PSQ"))):
                        data[sym] = b
                if len(data["SPY"]) < 150 or len(data["SH"]) < 150:
                    return jsonify({"error": "Not enough price history returned"}), 502
                c = _inv_cache[2] = {"ts": time.time(), "data": data}
            data = c["data"]
            common = set(b["d"] for b in data["SPY"]) & set(b["d"] for b in data["SH"])
            spy_bars = [b for b in data["SPY"] if b["d"] in common]
            sh = [b for b in data["SH"] if b["d"] in common]
            eq = inverse_backtest(spy_bars, {"SH": sh}, 0.0)["equity"]
        labels = regime_labels(spy_bars)
        reg = regime_split(eq, spy_bars, labels)
        counts = {k: sum(1 for d in [b["d"] for b in spy_bars] if labels.get(d) == k) for k in ("up", "down", "chop")}
        return jsonify({"name": names[i], "regimes": reg, "market_days": counts,
                        "pass_line": {"net_return": "above 0", "profit_factor": 1.3, "must_beat": "the S&P on the same days", "min_active_days": 10},
                        "notes": ["Up = S&P more than 1% above its 20-day average, down = more than 1% below, chop = within 1% either way. Each day's result is credited to the regime at the previous close, the one the strategy could actually see.",
                                  "IDLE means the strategy held nothing on at least all but 10 days of that regime, so there is nothing to judge.",
                                  "Technical rules only; sentiment and AI cannot be replayed on past data. Orders fill at the next day's open with 0.05% slippage per side.",
                                  "Profit factor here is total gain on winning days divided by total loss on losing days, so it can differ from the trade-based figure elsewhere."]})
    except Exception as e:
        return _safe_err(e)


_bt_cache_long = {"ts": 0, "bars": None, "years": 0}

def _bt_fetch_long(sym, start, feed="iex"):
    """Like _bt_fetch_one but follows Alpaca's page tokens, so histories longer than 1000 days come back whole."""
    out, token = [], None
    try:
        for _ in range(8):
            params = {"timeframe": "1Day", "start": start, "limit": 10000, "feed": feed, "adjustment": "split"}
            if token:
                params["page_token"] = token
            r = requests.get(f"{ALPACA_DATA_URL}/stocks/{sym}/bars", headers=alpaca_hdrs(), timeout=25, params=params)
            if not r.ok:
                return sym, (out or None)
            j = r.json()
            out += [{"d": b["t"][:10], "o": b["o"], "h": b["h"], "l": b["l"], "c": b["c"], "v": b["v"]} for b in j.get("bars", [])]
            token = j.get("next_page_token")
            if not token:
                break
    except Exception as e:
        logger.warning(f"long backtest bars {sym}: {e}")
        return sym, (out or None)
    return sym, out

def _bt_load_bars_long(years=5):
    """Same stocks as _bt_load_bars, but several years of history (own one-hour cache, same one-download-at-a-time lock)."""
    c = _bt_cache_long
    if c["bars"] and c["years"] == years and time.time() - c["ts"] < 3600:
        return c["bars"]
    with _bt_lock:
        if c["bars"] and c["years"] == years and time.time() - c["ts"] < 3600:
            return c["bars"]
        start = (datetime.utcnow() - timedelta(days=int(365 * years) + 10)).strftime("%Y-%m-%dT00:00:00Z")
        syms = sorted(set(MARKET_SCAN_LIST + ["SPY"]))
        out = {}
        with ThreadPoolExecutor(max_workers=8) as ex:
            for sym, bars in ex.map(lambda x: _bt_fetch_long(x, start), syms):
                if bars:
                    out[sym] = bars
        if out.get("SPY"):
            c["ts"], c["bars"], c["years"] = time.time(), out, years
        return out


@app.route("/api/backtest/falldips")
@require_api_key
def backtest_falldips_route():
    """Read-only: does buying oversold dips while the S&P is falling hold up over ~5 years (includes the 2022 bear market),
    in both halves and year by year? ?v=0..2, one per request. Research only: sends no orders, changes no settings."""
    try:
        variants = [
            ("A: buy sharp dips (RSI under 30) even while the S&P is falling, 4% stop", dict(strategy="mean_reversion", use_regime=False)),
            ("B: same dips, wider 7% stop", dict(strategy="mean_reversion", use_regime=False, stop_pct=7.0)),
            ("C: same dips, 4% stop + 5% circuit breaker (pauses buying 10 days after a 5% account drop)", dict(strategy="mean_reversion", use_regime=False, breaker_pct=5.0)),
        ]
        i = int(request.args.get("v", 0))
        if not 0 <= i < len(variants):
            return jsonify({"error": "bad variant"}), 400
        bars = _bt_load_bars_long(5)
        if not bars.get("SPY") or len(bars["SPY"]) < 400:
            return jsonify({"error": "Not enough price history returned"}), 502
        name, kw = variants[i]
        res = run_backtest(bars, **kw)
        spy_bars, eq = bars["SPY"], res["equity"][55:]
        labels = regime_labels(spy_bars)
        full = regime_split(eq, spy_bars, labels, beat_spy=False)
        k = len(eq) // 2
        halves = {"first": regime_split(eq[:k + 1], spy_bars, labels, beat_spy=False), "second": regime_split(eq[k:], spy_bars, labels, beat_spy=False)}
        years = {}
        for y in sorted(set(d[:4] for d, _ in eq)):
            part = [(d, e) for d, e in eq if d[:4] == y]
            if len(part) > 1:
                years[y] = regime_split(part, spy_bars, labels, beat_spy=False)
        f = full["down"]
        h1, h2 = halves["first"]["down"], halves["second"]["down"]
        ok = (f["active_days"] >= 10 and f["ret_pct"] > 0 and (f["profit_factor"] is None or f["profit_factor"] >= 1.3)
              and h1["ret_pct"] > 0 and h2["ret_pct"] > 0)
        counts = {k2: sum(1 for b in spy_bars if labels.get(b["d"]) == k2) for k2 in ("up", "down", "chop")}
        return jsonify({"name": name, "falling_verdict": "PASS" if ok else "FAIL", "full": full, "halves": halves,
                        "split_date": eq[k][0], "by_year": {y: {"down": v["down"], "up": v["up"], "chop": v["chop"]} for y, v in years.items()},
                        "market_days": counts, "first_day": spy_bars[0]["d"], "last_day": spy_bars[-1]["d"],
                        "pass_line": {"falling_market_net_return": "above 0", "profit_factor": 1.3, "both_halves": "positive", "min_active_days": 10},
                        "notes": ["PASS needs a net gain in falling markets over the whole history AND in each half, with a profit factor of 1.3 or better. Beating the S&P is NOT required here, since the S&P usually rebounded after these dips.",
                                  "Falling = the S&P closed more than 1% under its 20-day average the day before. Each day's result is credited to that previous-close regime.",
                                  "Uses today's scan-list stocks for the whole history, which flatters results a little (stocks that failed are not in the list). Technical rules only; orders fill at the next open with 0.05% slippage per side.",
                                  "The early part of this history is the 2022 bear market, the toughest test available."]})
    except Exception as e:
        return _safe_err(e)


def _bt_variant_report(bars, name, **kw):
    """Pure-ish helper: runs one backtest variant and returns the whole-history numbers, the early 70% / late 30% split by TIME,
    the return by year, how many stops were hit, and a PASS / FAIL verdict (profit factor 1.3+, drop under 8%, beats the S&P on the
    same dollars, gain in both time parts)."""
    return _bt_report_from_res(run_backtest(bars, **kw), name)


def _bt_report_from_res(res, name):
    """Scores a finished run (run_backtest or rotation_backtest output) the way _bt_variant_report describes."""
    sm = summarize_backtest(res)
    full, ins, oos = sm["full"], sm.get("in_sample") or {}, sm.get("out_of_sample") or {}
    def row(sc):
        t = sc.get("trades", {}) or {}
        return {"return_pct": sc.get("return_pct"), "spy_matched_pct": sc.get("spy_matched_pct"),
                "max_drawdown_pct": sc.get("max_drawdown_pct"), "profit_factor": t.get("profit_factor"),
                "trades": t.get("closed_trades", 0)}
    f, a1, a2 = row(full), row(ins), row(oos)
    tr = res["trades"]
    stops_hit = [t for t in tr if t.get("why") == "stop"]
    stop_losses = [(t["exit"] / t["entry"] - 1) * 100 for t in stops_hit if t["entry"]]
    eq = res["equity"][60:]
    years = {}
    for y in sorted(set(d[:4] for d, _ in eq)):
        part = [e for d, e in eq if d[:4] == y]
        if len(part) > 1 and part[0] > 0:
            years[y] = round((part[-1] / part[0] - 1) * 100, 2)
    pf_ok = f["profit_factor"] is not None and f["profit_factor"] >= 1.3
    dd_ok = f["max_drawdown_pct"] is not None and abs(f["max_drawdown_pct"]) < 8
    beat_ok = (f["return_pct"] or 0) > (f["spy_matched_pct"] or 0)
    halves_ok = (a1.get("return_pct") or 0) > 0 and (a2.get("return_pct") or 0) > 0
    return {"name": name, "verdict": "PASS" if (pf_ok and dd_ok and beat_ok and halves_ok) else "FAIL",
            "checks": {"profit_factor_1_3": pf_ok, "drop_under_8": dd_ok, "beats_sp_same_dollars": beat_ok, "both_time_parts_positive": halves_ok},
            "full": f, "early_70pct": a1, "late_30pct": a2, "split_date": sm.get("split_date"), "by_year": years,
            "stops_hit": len(stops_hit), "trades_total": len(tr),
            "avg_stop_loss_pct": round(sum(stop_losses) / len(stop_losses), 2) if stop_losses else None}


_BT_LONG_NOTES = ["PASS needs: profit factor 1.3+, worst drop under 8%, beating the S&P on the same dollars, and a gain in both the early 70% and the late 30% of the history (split by time).",
                  "Daily bars: a stop that a stock gaps through fills at the open price, as in real trading, so a wider stop does not protect against gaps. Technical rules only; orders fill at the next open with 0.05% slippage per side.",
                  "Uses today's scan-list stocks across the whole history, which flatters results a little, so weigh the late 30% most."]


@app.route("/api/backtest/stops")
@require_api_key
def backtest_stops_route():
    """Read-only: does a wider stop-loss beat today's 4% on the trend rules (3 of 3 signals, market filter ON)? ?v=0..3, one per request.
    Runs on ~5 years of history and splits it into an early 70% and a late 30% by TIME. Research only: sends no orders, changes no settings."""
    try:
        i = int(request.args.get("v", 0))
        stops = [4.0, 5.0, 6.0, 8.0]
        if not 0 <= i < len(stops):
            return jsonify({"error": "bad variant"}), 400
        bars = _bt_load_bars_long(5)
        if not bars.get("SPY") or len(bars["SPY"]) < 400:
            return jsonify({"error": "Not enough price history returned"}), 502
        stop = stops[i]
        out = _bt_variant_report(bars, f"Trend rules, {stop:g}% stop-loss", strategy="technical", min_signals=3, stop_pct=stop)
        out.update({"stop_pct": stop, "first_day": bars["SPY"][0]["d"], "last_day": bars["SPY"][-1]["d"],
                    "notes": ["Only the stop-loss changes; the buy rules (all 3 signals, market filter ON), the exits and the 10-day maximum hold are identical in every version."] + _BT_LONG_NOTES})
        return jsonify(out)
    except Exception as e:
        return _safe_err(e)


@app.route("/api/backtest/holds")
@require_api_key
def backtest_holds_route():
    """Read-only: does making the trend-break exit wait a few days (the paper log's profit is in holds of over 3 days) help?
    ?v=0..5 = minimum hold of 0 / 3 / 5 days, each with a 4% and a 6% stop. ~5 years, early 70% / late 30% split by TIME.
    Research only: sends no orders, changes no settings."""
    try:
        i = int(request.args.get("v", 0))
        combos = [(0, 4.0), (3, 4.0), (5, 4.0), (0, 6.0), (3, 6.0), (5, 6.0)]
        if not 0 <= i < len(combos):
            return jsonify({"error": "bad variant"}), 400
        bars = _bt_load_bars_long(5)
        if not bars.get("SPY") or len(bars["SPY"]) < 400:
            return jsonify({"error": "Not enough price history returned"}), 502
        hold, stop = combos[i]
        label = "no minimum hold" if hold == 0 else f"trend-break exit only after {hold} days"
        out = _bt_variant_report(bars, f"Trend rules, {label}, {stop:g}% stop-loss", strategy="technical", min_signals=3, stop_pct=stop, min_hold_days=hold)
        out.update({"min_hold_days": hold, "stop_pct": stop, "first_day": bars["SPY"][0]["d"], "last_day": bars["SPY"][-1]["d"],
                    "notes": ["Only the exit waiting period (and the stop) changes. The stop-loss still works on any day, and the 10-day maximum hold is the same in every version. The buy rules (all 3 signals, market filter ON) are identical."] + _BT_LONG_NOTES})
        return jsonify(out)
    except Exception as e:
        return _safe_err(e)


def rotation_backtest(spy, alt, sma_n=200, capital=1000.0, slip_pct=0.05, buffer_pct=0.0, trim=False):
    """Pure. Hold the S&P (SPY) while its close is above its own sma_n-day average, otherwise hold `alt` bars (e.g. a bond ETF) or cash
    when alt is None. Signal at the close, fill at the next open with slippage. Returns the same shape as run_backtest
    (equity, trades, exposure, spy) so it can be scored the same way. ETFs only, so there is no stock-list survivorship.
    buffer_pct > 0 adds a band: switch ON only above the average by that much and OFF only below it by that much (fewer false switches).
    trim=True starts the equity curve on the first day a signal exists (instead of sitting in cash for sma_n days).
    Also returns 'signal': where the rule stands on the last bar."""
    altd = {b["d"]: b for b in (alt or [])}
    closes = [b["c"] for b in spy]
    slip = slip_pct / 100.0
    cash, pos, want, equity, trades, exposure = float(capital), None, None, [], [], []
    on, gap = False, None
    for i, b in enumerate(spy):
        d = b["d"]
        cur = pos["sym"] if pos else None
        if want != cur:
            if pos:
                bar = b if cur == "SPY" else altd.get(d)
                if bar:
                    px = bar["o"] * (1 - slip)
                    cash += pos["qty"] * px
                    trades.append({"symbol": cur, "qty": pos["qty"], "entry": pos["entry"], "exit": px, "entry_d": pos["d"], "exit_d": d, "why": "signal", "short": False})
                    pos = None
            if want and cash > 0:
                bar = b if want == "SPY" else altd.get(d)
                if bar:
                    px = bar["o"] * (1 + slip)
                    pos = {"sym": want, "qty": cash / px, "entry": px, "d": d}
                    cash = 0.0
        val, gross = cash, 0.0
        if pos:
            bar = b if pos["sym"] == "SPY" else altd.get(d)
            mv = pos["qty"] * (bar["c"] if bar else pos["entry"])
            val += mv
            gross = mv
        equity.append((d, val))
        exposure.append((d, gross))
        if i + 1 >= sma_n:
            sma = sum(closes[i - sma_n + 1:i + 1]) / sma_n
            gap = (closes[i] / sma - 1.0) * 100.0 if sma > 0 else None
            if buffer_pct <= 0:
                on = closes[i] > sma
            elif not on and closes[i] > sma * (1 + buffer_pct / 100.0):
                on = True
            elif on and closes[i] < sma * (1 - buffer_pct / 100.0):
                on = False
            want = "SPY" if on else ("ALT" if alt else None)
    out = {"equity": equity, "trades": trades, "exposure": exposure, "breaker_trips": 0, "spy": [(b["d"], b["c"]) for b in spy],
           "signal": {"on": bool(on), "gap_pct": round(gap, 2) if gap is not None else None, "as_of": spy[-1]["d"] if spy else None, "sma_n": sma_n}}
    if trim and len(equity) >= sma_n:
        k = sma_n - 1
        out["equity"], out["exposure"], out["spy"] = equity[k:], exposure[k:], out["spy"][k:]
    return out


_rot_cache = {}

def _rot_bars(years=5):
    """SPY and IEF daily bars for the rotation test (own one-hour cache, shared download lock)."""
    c = _rot_cache.get(years)
    if c and time.time() - c["ts"] < 3600:
        return c["data"]
    with _bt_lock:
        c = _rot_cache.get(years)
        if c and time.time() - c["ts"] < 3600:
            return c["data"]
        start = (datetime.utcnow() - timedelta(days=int(365 * years) + 10)).strftime("%Y-%m-%dT00:00:00Z")
        data = {}
        for sym in ("SPY", "IEF", "QQQ"):
            bars = _bt_fetch_long(sym, start, "sip")[1] or []
            if len(bars) < 300 or (years >= 8 and bars[0]["d"] > (datetime.utcnow() - timedelta(days=int(365 * years) - 120)).strftime("%Y-%m-%d")):
                alt = _bt_fetch_long(sym, start, "iex")[1] or []
                if len(alt) > len(bars):
                    bars = alt
            data[sym] = bars
        if len(data["SPY"]) > 300:
            _rot_cache[years] = {"ts": time.time(), "data": data}
        return data


@app.route("/api/backtest/edges")
@require_api_key
def backtest_edges_route():
    """Read-only: three different kinds of edge on ~5 years, early 70% / late 30% split by TIME, same PASS bar as the other long tests.
    ?v=0 relative strength, 1 52-week breakout, 2 S&P above its 200-day average else bonds (IEF), 3 same but cash.
    Research only: sends no orders, changes no settings."""
    try:
        i = int(request.args.get("v", 0))
        if not 0 <= i <= 3:
            return jsonify({"error": "bad variant"}), 400
        if i <= 1:
            bars = _bt_load_bars_long(5)
            if not bars.get("SPY") or len(bars["SPY"]) < 400:
                return jsonify({"error": "Not enough price history returned"}), 502
            names = ["Relative strength: buy the strongest stocks (above their 20- and 50-day averages and beating the S&P's 60-day gain by 5+ points), market filter ON",
                     "52-week breakout: buy a close above the previous 252-day high on 1.2x average volume, market filter ON"]
            out = _bt_variant_report(bars, names[i], strategy=["rel_strength", "breakout"][i], stop_pct=4.0)
            first, last = bars["SPY"][0]["d"], bars["SPY"][-1]["d"]
        else:
            data = _rot_bars(5)
            if len(data.get("SPY", [])) < 400 or (i == 2 and len(data.get("IEF", [])) < 400):
                return jsonify({"error": "Not enough price history returned"}), 502
            spy = data["SPY"]
            if i == 2:
                common = set(b["d"] for b in spy) & set(b["d"] for b in data["IEF"])
                spy = [b for b in spy if b["d"] in common]
                alt = [b for b in data["IEF"] if b["d"] in common]
                name = "ETF rotation: hold the S&P (SPY) while it is above its 200-day average, otherwise hold bonds (IEF)"
            else:
                alt, name = None, "ETF rotation: hold the S&P (SPY) while it is above its 200-day average, otherwise cash"
            res = rotation_backtest(spy, alt)
            out = _bt_report_from_res(res, name)
            first, last = spy[0]["d"], spy[-1]["d"]
        out.update({"first_day": first, "last_day": last,
                    "notes": ["Relative strength and breakout use today's scan-list stocks priced under $100 (the live account's cap), with a 4% stop and the same exits as the trend rules; this flatters results a little, so weigh the late 30% most. The ETF versions have no such flattering.",
                              "The ETF rotation signal needs 200 days to start, so its early part begins later than the stock tests."] + _BT_LONG_NOTES})
        return jsonify(out)
    except Exception as e:
        return _safe_err(e)


_STRESS_WINDOWS = [("2018 Q4 sell-off", "2018-09-20", "2018-12-24"), ("2020 crash", "2020-02-19", "2020-04-07"),
                   ("2022 bear market", "2022-01-03", "2022-10-12"), ("2025 spring drop", "2025-02-19", "2025-04-08")]

def _window_return(series, d0, d1):
    """Pure. series: [(date, value)] oldest->newest. Percent change from the first point on/after d0 to the last point on/before d1,
    or None if the series does not cover the window."""
    pts = [(d, v) for d, v in series if d0 <= d <= d1]
    if len(pts) < 5 or not series or series[0][0] > d0 or series[-1][0] < d1:
        return None
    return (pts[-1][1] / pts[0][1] - 1.0) * 100.0 if pts[0][1] > 0 else None


@app.route("/api/backtest/rotation")
@require_api_key
def backtest_rotation_route():
    """Read-only: variants of the ETF trend rule (hold the ETF while it is above its own long average, otherwise cash), ~5 years.
    ?v=0..6; ?years=10 for the long version (default 5). Starts the clock on the first day a signal exists. Judged against buying and holding the same ETF:
    PASS = gain in both the early 70% and the late 30%, a maximum drop under 60% of buy-and-hold's, and at least 50% of buy-and-hold's return.
    Also reports what the rule says today. Research only: sends no orders, changes no settings."""
    try:
        i = int(request.args.get("v", 0))
        variants = [("SPY", 200, 0.0), ("SPY", 150, 0.0), ("SPY", 100, 0.0), ("SPY", 200, 2.0),
                    ("QQQ", 200, 0.0), ("QQQ", 150, 0.0), ("QQQ", 200, 2.0)]
        if not 0 <= i < len(variants):
            return jsonify({"error": "bad variant"}), 400
        sym, n, buf = variants[i]
        years = 10 if request.args.get("years") == "10" else 5
        data = _rot_bars(years)
        etf = data.get(sym, [])
        if len(etf) < 400:
            return jsonify({"error": "Not enough price history returned"}), 502
        res = rotation_backtest(etf, None, sma_n=n, buffer_pct=buf, trim=True)
        name = f"Hold {sym} while it is above its {n}-day average{' (with a ' + format(buf, 'g') + '% buffer)' if buf else ''}, otherwise cash"
        out = _bt_report_from_res(res, name)
        eq = res["equity"]
        closes = {b["d"]: b["c"] for b in etf}
        series = [closes[d] for d, _ in eq if d in closes]
        peak, bh_dd = 0.0, 0.0
        for c in series:
            peak = max(peak, c)
            if peak > 0:
                bh_dd = max(bh_dd, (peak - c) / peak * 100.0)
        bh_ret = (series[-1] / series[0] - 1.0) * 100.0 if len(series) > 1 and series[0] > 0 else None
        f, a1, a2 = out["full"], out["early_70pct"], out["late_30pct"]
        dd = abs(f.get("max_drawdown_pct") or 0)
        c1 = (a1.get("return_pct") or 0) > 0 and (a2.get("return_pct") or 0) > 0
        c2 = bh_dd > 0 and dd < 0.6 * bh_dd
        c3 = bh_ret is not None and bh_ret > 0 and (f.get("return_pct") or 0) >= 0.5 * bh_ret
        # stress windows: how the rule did against buy-and-hold inside each famous sell-off the history covers
        stress = []
        cl_series = [(d, closes[d]) for d, _ in eq if d in closes]
        for wname, d0, d1 in _STRESS_WINDOWS:
            r_rule, r_bh = _window_return(eq, d0, d1), _window_return(cl_series, d0, d1)
            if r_rule is not None and r_bh is not None:
                stress.append({"name": wname, "from": d0, "to": d1, "rule_pct": round(r_rule, 2), "buy_hold_pct": round(r_bh, 2)})
        big = [w for w in stress if w["buy_hold_pct"] <= -10.0]
        c4 = all(w["rule_pct"] > w["buy_hold_pct"] / 2.0 for w in big) if big else True
        out["stress_windows"] = stress
        out["generic_checks"], out["generic_verdict"] = out["checks"], out["verdict"]
        out["checks"] = {"both_time_parts_positive": c1, "drop_under_60pct_of_buy_hold": c2, "return_at_least_half_of_buy_hold": c3,
                         "loses_less_than_half_of_buy_hold_in_each_big_selloff": c4}
        out["verdict"] = "PASS" if (c1 and c2 and c3 and c4) else "FAIL"
        out["years"] = years
        out["price_days"] = len(etf); out["price_first"] = etf[0]["d"] if etf else None; out["years_asked"] = years
        out["buy_hold"] = {"symbol": sym, "return_pct": round(bh_ret, 2) if bh_ret is not None else None, "max_drawdown_pct": round(bh_dd, 2)}
        out["signal"] = res["signal"]
        out["symbol"], out["sma_n"], out["buffer_pct"] = sym, n, buf
        out["first_day"], out["last_day"] = eq[0][0], eq[-1][0]
        out["notes"] = ["The clock starts on the first day the average exists, so the numbers are not directly comparable with the previous ETF test (which sat in cash for the first 200 days).",
                        "The benchmark in the scorecard lines is the same ETF as the one held. The real yardstick here is buy-and-hold of that ETF over the same days, shown on its own line.",
                        "PASS needs: a gain in both the early 70% and late 30% of the history (split by time), a maximum drop under 60% of buy-and-hold's, at least half of buy-and-hold's return, and (where the history covers a sell-off of 10%+) losing less than half of what buy-and-hold lost inside each one. This is a different bar from the stock tests because this idea is meant to avoid big drops, not to beat the market in every year.",
                        "Only a handful of trades per version, so the profit factor means very little here. ETFs only, so there is no stock-list flattering. Signal at the close, fill at the next open with 0.05% slippage per side."]
        return jsonify(out)
    except Exception as e:
        return _safe_err(e)


def _lab_sim(bars_by_sym, target_fn, capital=1000.0, slip_pct=0.05, base="SPY"):
    """Pure. Day-by-day ETF simulator for the research lab. target_fn(i, cur) is called at the CLOSE of day i of the `base` calendar and
    returns the symbol to hold from the next open (or None for cash). Fills at the next open with slippage. Same output shape as run_backtest."""
    cal = bars_by_sym[base]
    maps = {s_: {b["d"]: b for b in bl} for s_, bl in bars_by_sym.items()}
    slip = slip_pct / 100.0
    cash, pos, want, equity, trades, exposure = float(capital), None, None, [], [], []
    for i, b in enumerate(cal):
        d = b["d"]
        cur = pos["sym"] if pos else None
        if want != cur:
            if pos:
                bar = maps[cur].get(d)
                if bar:
                    px = bar["o"] * (1 - slip)
                    cash += pos["qty"] * px
                    trades.append({"symbol": cur, "qty": pos["qty"], "entry": pos["entry"], "exit": px, "entry_d": pos["d"], "exit_d": d, "why": "signal", "short": False})
                    pos = None
            if want and cash > 0:
                bar = maps[want].get(d)
                if bar:
                    px = bar["o"] * (1 + slip)
                    pos = {"sym": want, "qty": cash / px, "entry": px, "d": d}
                    cash = 0.0
        val, gross = cash, 0.0
        if pos:
            bar = maps[pos["sym"]].get(d)
            mv = pos["qty"] * (bar["c"] if bar else pos["entry"])
            val += mv
            gross = mv
        equity.append((d, val))
        exposure.append((d, gross))
        want = target_fn(i, pos["sym"] if pos else None)
    return {"equity": equity, "trades": trades, "exposure": exposure, "breaker_trips": 0, "spy": [(b["d"], b["c"]) for b in cal]}


def _lab_overnight(bars, capital=1000.0, slip_pct=0.05):
    """Pure. Buy at every close, sell at the next open (own the market only overnight). Slippage on both fills, every day."""
    slip = slip_pct / 100.0
    val, equity, trades, exposure = float(capital), [], [], []
    for i in range(len(bars) - 1):
        b, nb = bars[i], bars[i + 1]
        entry, exit_ = b["c"] * (1 + slip), nb["o"] * (1 - slip)
        if entry <= 0:
            continue
        qty = val / entry
        val = qty * exit_
        trades.append({"symbol": "SPY", "qty": qty, "entry": entry, "exit": exit_, "entry_d": b["d"], "exit_d": nb["d"], "why": "signal", "short": False})
        equity.append((nb["d"], val))
        exposure.append((nb["d"], val * 0.35))   # held about 17.5 of 24 hours; counted generously for the matched-exposure comparison
    return {"equity": equity, "trades": trades, "exposure": exposure, "breaker_trips": 0, "spy": [(b["d"], b["c"]) for b in bars[1:]]}


def _lab_rsi2_target(bars, sym, trend_n=200, buy_below=10.0, sell_above=65.0):
    cl = [b["c"] for b in bars]
    def fn(i, cur):
        w = cl[max(0, i - 40):i + 1]
        r = _rsi(w, 2)
        if r is None or i < trend_n:
            return None
        if cur == sym:
            return None if r > sell_above else sym
        sma = sum(cl[i - trend_n + 1:i + 1]) / trend_n
        return sym if (cl[i] > sma and r < buy_below) else None
    return fn


def _lab_turn_of_month_target(bars):
    months = {}
    for i, b in enumerate(bars):
        months.setdefault(b["d"][:7], []).append(i)
    first, last = {}, {}
    for m, idx in months.items():
        for k, i in enumerate(idx):
            first[i] = k
            last[i] = len(idx) - 1 - k
    def fn(i, cur):
        return "SPY" if (last.get(i, 99) <= 1 or first.get(i, 99) <= 1) else None
    return fn


def _lab_dual_target(spy, qqq, ief, lookback=126, every=21):
    sc, qc, ic = [b["c"] for b in spy], {b["d"]: b["c"] for b in qqq}, {b["d"]: b["c"] for b in ief}
    dates = [b["d"] for b in spy]
    def ret(series_by_d, i):
        a, b_ = series_by_d.get(dates[i - lookback]), series_by_d.get(dates[i])
        return (b_ / a - 1.0) if (a and b_) else None
    def fn(i, cur):
        if i < lookback:
            return None
        if i % every != 0:
            return cur
        cands = [("SPY", sc[i] / sc[i - lookback] - 1.0), ("QQQ", ret(qc, i)), ("IEF", ret(ic, i))]
        cands = [(s_, r) for s_, r in cands if r is not None]
        stocks = [(s_, r) for s_, r in cands if s_ != "IEF"]
        if stocks:
            best = max(stocks, key=lambda x: x[1])
            if best[1] > 0:
                return best[0]
        bond = [r for s_, r in cands if s_ == "IEF"]
        return "IEF" if bond and bond[0] > 0 else None
    return fn


_LAB_VARIANTS = [
    "Dip rule on SPY: buy when RSI(2) is under 10 while SPY is above its 200-day average, sell when RSI(2) goes over 65",
    "Dip rule on QQQ: same rule on the Nasdaq-100 ETF",
    "Overnight only: own SPY from each close to the next open, every day",
    "Turn of the month: own SPY for about the last 2 and first 3 trading days of each month",
    "Switch to the strongest of SPY, QQQ or bonds (IEF) every month by 6-month return, cash if nothing is rising",
]


@app.route("/api/backtest/lab")
@require_api_key
def backtest_lab_route():
    """Read-only research lab: five different ideas on ETFs over ~10 years (?v=0..4, one per request), scored like the other tests.
    Research only: sends no orders, changes no settings."""
    try:
        i = int(request.args.get("v", 0))
        if not 0 <= i < len(_LAB_VARIANTS):
            return jsonify({"error": "bad variant"}), 400
        years = 10 if request.args.get("years", "10") != "5" else 5
        data = _rot_bars(years)
        spy, qqq, ief = data.get("SPY", []), data.get("QQQ", []), data.get("IEF", [])
        if len(spy) < 400:
            return jsonify({"error": "Not enough price history returned"}), 502
        if i == 0:
            res = _lab_sim({"SPY": spy}, _lab_rsi2_target(spy, "SPY"))
        elif i == 1:
            if len(qqq) < 400:
                return jsonify({"error": "Not enough price history returned"}), 502
            res = _lab_sim({"SPY": qqq, "QQQ": qqq}, _lab_rsi2_target(qqq, "QQQ"))
        elif i == 2:
            res = _lab_overnight(spy)
        elif i == 3:
            res = _lab_sim({"SPY": spy}, _lab_turn_of_month_target(spy))
        else:
            if len(qqq) < 400 or len(ief) < 400:
                return jsonify({"error": "Not enough price history returned"}), 502
            res = _lab_sim({"SPY": spy, "QQQ": qqq, "IEF": ief}, _lab_dual_target(spy, qqq, ief))
        out = _bt_report_from_res(res, _LAB_VARIANTS[i])
        eq = res["equity"]
        bh = res["spy"]
        d0 = eq[0][0] if eq else None
        bh_vals = [c for d, c in bh if d0 and d >= d0]
        bh_ret = (bh_vals[-1] / bh_vals[0] - 1.0) * 100.0 if len(bh_vals) > 1 and bh_vals[0] > 0 else None
        peak, bh_dd = 0.0, 0.0
        for c in bh_vals:
            peak = max(peak, c)
            if peak > 0:
                bh_dd = max(bh_dd, (peak - c) / peak * 100.0)
        out["buy_hold"] = {"symbol": "QQQ" if i == 1 else "SPY", "return_pct": round(bh_ret, 2) if bh_ret is not None else None, "max_drawdown_pct": round(bh_dd, 2)}
        gross = [g for _, g in res["exposure"]]
        vals = [v for _, v in eq]
        out["avg_exposure_pct"] = round(sum(g / v for g, v in zip(gross, vals) if v > 0) / max(1, len(vals)) * 100.0, 1)
        out["first_day"], out["last_day"] = (eq[0][0], eq[-1][0]) if eq else (None, None)
        out["price_days"], out["price_first"], out["years_asked"] = len(spy), spy[0]["d"], years
        out["notes"] = ["PASS needs: profit factor 1.3+, worst drop under 8%, beating the S&P on the same dollars at the same time invested, and a gain in both the early 70% and the late 30% (split by time). Ideas 2 and 5 are designed to be invested most of the time, so they usually cannot pass the 8% drop bar; read their buy-and-hold line instead.",
                        "ETFs only (no stock-list flattering). Signal at the close, fill at the next open with 0.05% slippage per side. No taxes, and no fees beyond that slippage. The overnight idea pays the slippage twice every day, which is its real-world problem."]
        return jsonify(out)
    except Exception as e:
        return _safe_err(e)


def _gap_report(bars, trades, stop_pct=4.0, big_gap_pct=4.0):
    """Pure. How much did overnight gaps cost? bars: {sym: [{'d','o','h','l','c'}...]}, trades: run_backtest trades.
    Gap-through stop exits (filled at the open, worse than the stop price) are compared with a fill exactly at the stop."""
    stops = [t for t in trades if t.get("why") == "stop" and not t.get("short")]
    gap_cost, by_sym, gapped = 0.0, {}, 0
    for t in stops:
        stop_px = t["entry"] * (1 - stop_pct / 100.0)
        if t["exit"] < stop_px * 0.999:
            c = (stop_px - t["exit"]) * t["qty"]
            gap_cost += c
            gapped += 1
            by_sym[t["symbol"]] = by_sym.get(t["symbol"], 0.0) + c
    pnl = sum((t["exit"] - t["entry"]) * t["qty"] for t in trades if not t.get("short"))
    losses = -sum(min(0.0, (t["exit"] - t["entry"]) * t["qty"]) for t in trades if not t.get("short"))
    freq = []
    for sym, bl in bars.items():
        if sym in ("SPY", "QQQ", "IEF") or len(bl) < 60:
            continue
        n = sum(1 for k in range(1, len(bl)) if bl[k - 1]["c"] > 0 and (bl[k]["o"] / bl[k - 1]["c"] - 1.0) * 100.0 <= -big_gap_pct)
        freq.append((sym, n, round(n / (len(bl) - 1) * 100.0, 2)))
    freq.sort(key=lambda x: -x[1])
    # holding-length buckets (trading days between entry and exit dates in the SPY calendar)
    cal = {b["d"]: i for i, b in enumerate(bars.get("SPY") or [])}
    buckets = {"next day (1 day)": [0, 0, 0.0], "2-3 days": [0, 0, 0.0], "4+ days": [0, 0, 0.0]}
    for t in trades:
        if t.get("short") or t["entry_d"] not in cal or t["exit_d"] not in cal:
            continue
        n = cal[t["exit_d"]] - cal[t["entry_d"]]
        k = "next day (1 day)" if n <= 1 else ("2-3 days" if n <= 3 else "4+ days")
        v = (t["exit"] - t["entry"]) * t["qty"]
        buckets[k][0] += 1; buckets[k][1] += 1 if v > 0 else 0; buckets[k][2] += v
    return {
        "trades": len(trades), "net_pnl": round(pnl, 2), "total_losses": round(losses, 2),
        "stop_exits": len(stops), "stops_gapped_through": gapped,
        "gap_cost": round(gap_cost, 2),
        "gap_cost_share_of_losses_pct": round(gap_cost / losses * 100.0, 1) if losses > 0 else None,
        "pnl_if_stops_filled_at_stop": round(pnl + gap_cost, 2),
        "gap_cost_by_stock": sorted([[k, round(v, 2)] for k, v in by_sym.items()], key=lambda x: -x[1])[:8],
        "big_gap_days_by_stock": [[s_, n, pc] for s_, n, pc in freq[:8]],
        "by_hold_length": [{"hold": k, "trades": v[0], "win_rate_pct": round(v[1] / v[0] * 100.0, 1) if v[0] else None, "pnl": round(v[2], 2)} for k, v in buckets.items()],
    }


@app.route("/api/backtest/gaps")
@require_api_key
def backtest_gaps_route():
    """Read-only: what do overnight gaps cost the current rules? Research only: sends no orders and changes no settings."""
    try:
        bars = _bt_load_bars(2)
        if not bars.get("SPY") or len(bars["SPY"]) < 150:
            return jsonify({"error": "Not enough price history returned"}), 502
        res = run_backtest(bars, strategy="technical", min_signals=3)
        stop_pct = 4.0
        rep = _gap_report(bars, res["trades"], stop_pct=stop_pct)
        rep["days"] = len(bars["SPY"])
        rep["notes"] = ["Technical rules only (trend, momentum, volume), orders fill at the next open with 0.05% slippage per side, stop-loss -4%.",
                        "'Gapped through' means the stock opened below the stop price, so the sale happened at the open, worse than -4%. Gap cost is the extra loss compared with selling exactly at -4%.",
                        "This measures the problem. It does not prove any fix works; a fix would need its own test."]
        return jsonify(rep)
    except Exception as e:
        return _safe_err(e)


# ---------------------------------------------------------------------------
# tastytrade (futures broker) - READ-ONLY connection check, sandbox only.
# Signs in with the saved refresh token, then reads the account list, balances
# and positions. It never places, changes or cancels an order. Any base URL
# other than the tastytrade sandbox is refused, so a wrong Render value can
# not point this at the real account. Secrets live only in Render.
# ---------------------------------------------------------------------------
TASTY_BASE_URL = os.environ.get("TASTY_BASE_URL", "https://api.cert.tastyworks.com").strip().rstrip("/")
TASTY_ACCOUNT = os.environ.get("TASTY_ACCOUNT", "").strip()
TASTY_CLIENT_ID = os.environ.get("TASTY_CLIENT_ID", "").strip()
TASTY_CLIENT_SECRET = os.environ.get("TASTY_CLIENT_SECRET", "").strip()
TASTY_REFRESH_TOKEN = os.environ.get("TASTY_REFRESH_TOKEN", "").strip()
_TASTY_UA = "precision-alpha/1.0"
_TASTY_SANDBOX_HOSTS = ("api.cert.tastyworks.com",)
_tasty_tok = {"token": None, "exp": 0.0}
_tasty_lock = threading.Lock()


def tasty_missing():
    """Names of the Render settings that are still empty."""
    need = [("TASTY_ACCOUNT", TASTY_ACCOUNT), ("TASTY_CLIENT_ID", TASTY_CLIENT_ID),
            ("TASTY_CLIENT_SECRET", TASTY_CLIENT_SECRET), ("TASTY_REFRESH_TOKEN", TASTY_REFRESH_TOKEN)]
    return [n for n, v in need if not v]


def tasty_is_sandbox(base=None):
    b = (base or TASTY_BASE_URL or "").lower()
    if not b.startswith("https://"):
        return False
    host = b[len("https://"):].split("/")[0].split(":")[0]
    return host in _TASTY_SANDBOX_HOSTS


def _tasty_scrub(text):
    """Remove any secret value from text before it is shown or logged."""
    t = str(text or "")
    for v in (TASTY_CLIENT_SECRET, TASTY_REFRESH_TOKEN, _tasty_tok.get("token")):
        if v and len(str(v)) >= 6:
            t = t.replace(str(v), "***")
    return t[:200]


def _tasty_access_token(force=False):
    """A 15-minute access token, minted from the refresh token and reused until
    about a minute before it expires."""
    if not tasty_is_sandbox():
        raise RuntimeError("blocked: TASTY_BASE_URL is not the tastytrade sandbox")
    with _tasty_lock:
        if not force and _tasty_tok["token"] and time.time() < _tasty_tok["exp"] - 60:
            return _tasty_tok["token"]
        r = requests.post(TASTY_BASE_URL + "/oauth/token", json={
            "grant_type": "refresh_token", "refresh_token": TASTY_REFRESH_TOKEN,
            "client_id": TASTY_CLIENT_ID, "client_secret": TASTY_CLIENT_SECRET,
        }, headers={"User-Agent": _TASTY_UA, "Content-Type": "application/json", "Accept": "application/json"}, timeout=15)
        if not r.ok:
            raise RuntimeError("tastytrade sign-in failed (HTTP %s)" % r.status_code)
        j = r.json() or {}
        tok = j.get("access_token")
        if not tok:
            raise RuntimeError("tastytrade sign-in returned no access token")
        try:
            life = float(j.get("expires_in") or 900)
        except (TypeError, ValueError):
            life = 900.0
        _tasty_tok["token"], _tasty_tok["exp"] = tok, time.time() + life
        return tok


def _tasty_get(path):
    """GET only. Retries once with a fresh token if the old one was refused."""
    if not tasty_is_sandbox():
        raise RuntimeError("blocked: TASTY_BASE_URL is not the tastytrade sandbox")
    for attempt in (0, 1):
        tok = _tasty_access_token(force=bool(attempt))
        r = requests.get(TASTY_BASE_URL + path, headers={"Authorization": "Bearer " + tok, "User-Agent": _TASTY_UA, "Accept": "application/json"}, timeout=15)
        if r.status_code == 401 and attempt == 0:
            continue
        if not r.ok:
            raise RuntimeError("tastytrade request %s failed (HTTP %s)" % (path.split("?")[0], r.status_code))
        return r.json() or {}
    raise RuntimeError("tastytrade request refused")


_TASTY_BAL_KEYS = ("net-liquidating-value", "cash-balance", "equity-buying-power", "derivative-buying-power",
                   "futures-margin-requirement", "available-trading-funds", "maintenance-requirement", "pending-cash")


def tasty_snapshot():
    """Account found? balances? open positions? Read-only."""
    out = {}
    accts = ((_tasty_get("/customers/me/accounts").get("data") or {}).get("items")) or []
    nums = []
    for it in accts:
        acc = it.get("account") if isinstance(it.get("account"), dict) else it
        n = (acc or {}).get("account-number")
        if n:
            nums.append(n)
    out["account_found"] = TASTY_ACCOUNT in nums
    if not out["account_found"]:
        out["accounts_on_this_login"] = len(nums)
        return out
    bal = (_tasty_get("/accounts/%s/balances" % TASTY_ACCOUNT).get("data")) or {}
    out["balances"] = {k: bal.get(k) for k in _TASTY_BAL_KEYS if k in bal}
    out["balance_fields_available"] = len(bal)
    pos = ((_tasty_get("/accounts/%s/positions" % TASTY_ACCOUNT).get("data") or {}).get("items")) or []
    out["open_positions"] = len(pos)
    out["positions"] = [{"symbol": p.get("symbol"), "type": p.get("instrument-type"), "qty": p.get("quantity"),
                         "direction": p.get("quantity-direction")} for p in pos[:20]]
    return out


@app.route("/api/tasty/status")
@require_api_key
def tasty_status_route():
    """Read-only: can the app sign in to the tastytrade sandbox and read the account? Sends no orders."""
    out = {"read_only": True, "orders_sent": 0, "environment": "sandbox" if tasty_is_sandbox() else "BLOCKED (not the sandbox)",
           "account": ("..." + TASTY_ACCOUNT[-4:]) if TASTY_ACCOUNT else None}
    miss = tasty_missing()
    if miss:
        out.update({"ok": False, "missing_settings": miss})
        return jsonify(out)
    if not tasty_is_sandbox():
        out.update({"ok": False, "error": "TASTY_BASE_URL must be https://api.cert.tastyworks.com for now. Nothing was contacted."})
        return jsonify(out), 400
    try:
        out.update(tasty_snapshot())
        out["ok"] = bool(out.get("account_found"))
        if not out["ok"]:
            out["error"] = "Signed in, but the account number in TASTY_ACCOUNT is not on this login."
    except Exception as e:
        out["ok"] = False
        out["error"] = _tasty_scrub(e)
    return jsonify(out)


@app.route("/api/backtest/moves")
@require_api_key
def backtest_moves_route():
    """Read-only: does trading more (looser entry bar, small buys in a down-market) beat the current rules? ?v=0..3, one per request.
    Research only: sends no orders and changes no settings."""
    try:
        bars = _bt_load_bars(2)
        if not bars.get("SPY") or len(bars["SPY"]) < 150:
            return jsonify({"error": "Not enough price history returned"}), 502
        variants = [
            ("A: today's rules (all 3 signals, no buying while the S&P is under its 20-day average)", dict(strategy="technical", min_signals=3)),
            ("B: looser entry bar (2 of 3 signals), still no buying in a down market", dict(strategy="technical", min_signals=2)),
            ("C: today's entry bar, plus half-size buys in a down market when all 3 signals agree", dict(strategy="technical", min_signals=3, bear_frac=0.5, bear_min_signals=3)),
            ("D: B and C together (2 of 3 signals in an up market, half-size buys in a down market when all 3 agree)", dict(strategy="technical", min_signals=2, bear_frac=0.5, bear_min_signals=3)),
        ]
        v = request.args.get("v")
        sel = [variants[int(v)]] if v is not None and 0 <= int(v) < len(variants) else variants
        reports = [robustness_report(bars, n, **kw) for n, kw in sel]
        return jsonify({"days": len(bars["SPY"]), "reports": reports,
                        "pass_line": {"profit_factor": 1.3, "max_drawdown_pct": 8.0, "must_beat": "S&P buy-and-hold over the same days"},
                        "notes": ["Technical rules only (trend, momentum, volume). Sentiment and AI signals cannot be replayed on past data, so this tests the gates, not the whole app.",
                                  "Orders fill at the next day's open with 0.05% slippage per side.",
                                  "A variant only counts if it passes on both the first 70% and the last 30% of the history, not just overall."]})
    except Exception as e:
        return _safe_err(e)


@app.route("/api/backtest/short")
@require_api_key
def backtest_short_route():
    """Read-only: would the mirrored rules, selling short while the S&P is below its 20-day average, have made money? ?v=0..3, one per request.
    Paper research only: sends no orders, and your live account is a cash account that cannot short."""
    try:
        bars = _bt_load_bars(2)
        if not bars.get("SPY") or len(bars["SPY"]) < 150:
            return jsonify({"error": "Not enough price history returned"}), 502
        variants = [
            ("A: short when the S&P is under its 20-day average; 2 of 3 mirrored signals; cover when the price closes back above its 20-day average; 4% stop", dict(strategy="technical", min_signals=2, shorts=True)),
            ("B: same, but all 3 mirrored signals must agree", dict(strategy="technical", min_signals=3, shorts=True)),
            ("C: only short in a real sell-off (S&P at least 3% under its 20-day average), 2 of 3 signals", dict(strategy="technical", min_signals=2, shorts=True, short_below_pct=3.0)),
            ("D: same as A with a wider 7% stop above the entry", dict(strategy="technical", min_signals=2, shorts=True, stop_pct=7.0)),
        ]
        v = request.args.get("v")
        sel = [variants[int(v)]] if v is not None and 0 <= int(v) < len(variants) else variants
        reports = [robustness_report(bars, n, **kw) for n, kw in sel]
        return jsonify({"days": len(bars["SPY"]), "reports": reports,
                        "notes": ["Shorts are only opened while the S&P is below its 20-day average. In an up-trending market these rules would do nothing, so the result reflects only the down periods in the data.",
                                  "Signals mirror the buy side: price under its 20-day average, RSI between 30 and 60, volume above 1.2x average. Sentiment and AI cannot be replayed on past data.",
                                  "Orders fill at the next day's open with 0.05% slippage per side. Borrow fees, hard-to-borrow stocks and margin interest are NOT modelled, so real results would be lower.",
                                  "Your live account is a cash account and cannot sell short. This is research for the paper account only."]})
    except Exception as e:
        return _safe_err(e)


@app.route("/api/backtest")
@require_api_key
def backtest_route():
    """Read-only: replays technical rules on ~2 years of daily bars. Sends no orders."""
    try:
        bars = _bt_load_bars(2)
        if not bars.get("SPY") or len(bars["SPY"]) < 100:
            return jsonify({"error": "Not enough price history returned"}), 502
        variants = []
        for n, label in ((3, "all 3 agree"), (2, "2 of 3 agree")):
            variants += [
                (f"Trend + momentum + volume ({label}) · market filter ON (strict)", dict(strategy="technical", min_signals=n)),
                (f"Trend + momentum + volume ({label}) · market filter loosened (S&P may be up to 2% below its 20-day average)", dict(strategy="technical", min_signals=n, regime_buffer_pct=2.0)),
                (f"Trend + momentum + volume ({label}) · market filter OFF", dict(strategy="technical", min_signals=n, use_regime=False)),
            ]
        variants.append(("Mean reversion (buy a sharp dip, sell the bounce)", dict(strategy="mean_reversion")))
        results = []
        for name, kw in variants:
            results.append({"name": name, "result": summarize_backtest(run_backtest(bars, **kw))})
        return jsonify({"symbols": len([k for k in bars if k != "SPY"]), "days": len(bars["SPY"]), "variants": results,
                        "notes": ["Technical rules only; sentiment and AI signals cannot be replayed on past data.",
                                  "Orders fill at the next day's open with 0.05% slippage per side.",
                                  "'S&P with the same dollars' puts the same amount of money into the S&P on the same days the strategy was invested, so the comparison is fair.",
                                  "Ignores cash-account settlement delays, so real results would trade less often."]})
    except Exception as e:
        return _safe_err(e)


@app.route("/api/news/<symbol>")
def get_news(symbol):
    """Get latest news for a stock symbol"""
    if not _SYMBOL_RE.fullmatch(symbol):
        return jsonify({"error": "invalid symbol"}), 400
    try:
        res = requests.get(
            "https://data.alpaca.markets/v1beta1/news",
            params={"symbols": symbol, "limit": 5},
            headers=alpaca_hdrs(), timeout=10
        )
        if res.ok:
            return jsonify(res.json()), 200
        return jsonify({"news": []}), 200
    except Exception as e:
        return _safe_err(e)

@app.route("/api/news/market")
def get_market_news():
    """Get latest general market news"""
    try:
        res = requests.get(
            f"https://data.alpaca.markets/v1beta1/news?limit=10",
            headers=alpaca_hdrs(), timeout=10
        )
        if res.ok:
            return jsonify(res.json()), 200
        return jsonify({"news": []}), 200
    except Exception as e:
        return _safe_err(e)

# Benchmark state — persists in memory (resets on server restart)
benchmark_state = {
    'real_value': 0.0,
    'history': [],
}

@app.route("/api/benchmark/get")
def get_benchmark():
    return jsonify(benchmark_state)

@app.route("/api/benchmark/update", methods=["POST"])
@require_api_key
def update_benchmark():
    data = request.get_json()
    val = float(data.get('real_value', 0))
    benchmark_state['real_value'] = val
    benchmark_state['history'].insert(0, {
        'date': datetime.now(pytz.timezone('America/New_York')).strftime('%m/%d/%Y'),
        'time': datetime.now(pytz.timezone('America/New_York')).strftime('%I:%M:%S %p'),
        'real_value': val,
    })
    benchmark_state['history'] = benchmark_state['history'][:30]
    return jsonify({"status": "saved", "real_value": val})

# ===========================================================================
# Customer engine (Phase 2, step 2)
# A SEPARATE engine for customers who connected their own Alpaca PAPER account
# and switched Automatic trading on. It never touches the owner's engine,
# state, ledger or Alpaca keys. It starts only if CUSTOMER_ENGINE=1 is set in
# Render, trades paper accounts only, and only for customers whose settings
# say engine_enabled = true. Rules are the same as the owner's engine, scaled
# by each customer's own risk level.
# ===========================================================================
CUST_ALPACA_BASE = "https://paper-api.alpaca.markets/v2"
CUST_BASE_RULES = {"scaleOutTier1Frac": 0.34, "scaleOutTier2Frac": 0.33, "cooldownMinutes": 30}
customer_engine = {"paused": False, "last_cycle": "", "last_users": 0, "last_error": "", "running": False}
_cust_shared = {"ts": 0.0, "signals": {}, "regime": None}
_cust_shared_lock = threading.Lock()

def _cust_hdrs(token):
    return {"Authorization": f"Bearer {token}", "Content-Type": "application/json"}

def _cust_rules(level):
    prof = RISK_PROFILES.get(level) or RISK_PROFILES["balanced"]
    r = dict(CUST_BASE_RULES)
    r.update(prof["rules"])
    return r, prof["confluence_offset"]

def _cust_conf_required(regime, offset):
    """Same bar as the owner's engine (see confluence_threshold_for_regime), with THIS customer's offset."""
    if regime.get("trend") == "bear":
        return None, None
    if regime.get("trend") == "bull" and regime.get("volatility") == "low":
        required, out_of = 3, 5
    else:
        required, out_of = 4, 5
    return max(2, min(out_of, required + offset)), out_of

def _cust_base_signals(price, closes, vol_data, sentiment):
    """The four signals that do not depend on anyone's risk level."""
    sig = []
    sma20 = _sma(closes, 20) if closes else None
    if sma20 is not None:
        sig.append(("trend", price > sma20))
    rsi = _rsi(closes) if closes else None
    if rsi is not None:
        sig.append(("momentum", 40 <= rsi <= 70))
    if vol_data and vol_data.get("volume_ratio") is not None:
        sig.append(("volume", vol_data["volume_ratio"] > 1.2))
    if sentiment and sentiment.get("score") is not None:
        sig.append(("sentiment", sentiment["score"] >= 20))
    return sig

def _cust_refresh_shared(force=False):
    """ONE AI scan for ALL customers (cached 4 minutes), so cost does not grow with customer count."""
    with _cust_shared_lock:
        _cust_refresh_shared_locked(force)

def _cust_refresh_shared_locked(force=False):
    now = time.time()
    if not force and _cust_shared["signals"] and now - _cust_shared["ts"] < 240:
        return
    signals = {}
    regime = get_market_regime()
    for symbol in MARKET_SCAN_LIST:
        try:
            qr = requests.get(f"{ALPACA_DATA_URL}/stocks/{symbol}/trades/latest", headers=alpaca_hdrs(), timeout=10)
            if not qr.ok:
                continue
            price = qr.json().get("trade", {}).get("p", 0)
            if not price or price < 5 or price > 500:
                continue
            end = datetime.utcnow().isoformat() + "Z"
            start = (datetime.utcnow() - timedelta(days=3)).isoformat() + "Z"
            br = requests.get(f"{ALPACA_DATA_URL}/stocks/{symbol}/bars?timeframe=1Day&start={start}&end={end}&limit=5", headers=alpaca_hdrs(), timeout=10)
            price_change = 0
            if br.ok:
                bars = br.json().get("bars", [])
                if len(bars) >= 2:
                    price_change = bars[-1]["c"] - bars[-2]["c"]
            ai, vol_data, sentiment = quick_ai_check(symbol, price, price_change)
            closes = get_daily_closes(symbol, days=30)
            signals[symbol] = {"price": price, "ai": ai, "base": _cust_base_signals(price, closes, vol_data, sentiment)}
        except Exception:
            continue
        time.sleep(0.5)
    _cust_shared["signals"], _cust_shared["regime"], _cust_shared["ts"] = signals, regime, time.time()
    engine_state["ai_calls"] = int(engine_state.get("ai_calls", 0)) + len(signals)      # rough AI usage counter (one AI check per stock per scan)

def _cust_state_load(uid):
    try:
        rows = _sb_rows("user_state", {"user_id": f"eq.{uid}", "select": "data"})
        st = (rows[0].get("data") if rows else None) or {}
    except Exception:
        st = {}
    st.setdefault("cooldowns", {}); st.setdefault("scale_state", {}); st.setdefault("feed", [])
    return st

def _cust_state_save(uid, st):
    try:
        _sb_upsert("user_state", {"user_id": uid, "data": st, "updated_at": datetime.utcnow().isoformat() + "Z"})
    except Exception as e:
        logger.error(f"customer state save failed: {e}")

def _cust_log(st, msg):
    t = datetime.now(pytz.timezone("America/New_York")).strftime("%m-%d %I:%M %p")
    st["feed"].insert(0, f"{t} · {msg}")
    st["feed"] = st["feed"][:30]

def _cust_cooldown_left(st, sym, side, mins):
    t = (st["cooldowns"].get(sym) or {}).get(side)
    if not t or mins <= 0:
        return 0
    left = mins - (time.time() - t) / 60.0
    return left if left > 0 else 0

def _cust_conn(token):
    """How to talk to a customer's paper account (OAuth token)."""
    return {"base": CUST_ALPACA_BASE, "hdrs": _cust_hdrs(token), "dry": False}

def _cust_order(conn, sym, qty, side, notional=None):
    if conn.get("dry"):
        return True      # practice run: pretend it worked, send nothing
    try:
        body = {"symbol": sym, "side": side, "type": "market", "time_in_force": "day"}
        if notional:                       # live fractional buy: a dollar amount
            body["notional"] = f"{float(notional):.2f}"
        else:
            body["qty"] = f"{qty:.6f}" if isinstance(qty, float) else str(qty)
        r = requests.post(f"{conn['base']}/orders", headers=conn["hdrs"], timeout=10, json=body)
        if r.ok:
            conn["last_err"] = None
            try:      # remember the order id so the feed can later confirm what Alpaca really did with it
                conn.setdefault("placed", []).append({"id": (r.json() or {}).get("id"), "sym": sym, "side": side,
                                                      "qty": body.get("qty"), "notional": body.get("notional"), "t": time.time()})
            except Exception:
                pass
            return True
        try:
            why = (r.json() or {}).get("message") or r.text[:120]
        except Exception:
            why = r.text[:120]
        conn["last_err"] = f"Alpaca said no ({r.status_code}): {str(why)[:120]}"
        return False
    except Exception as e:
        conn["last_err"] = f"Could not confirm with Alpaca ({type(e).__name__}). The order may or may not have gone through; the engine checks Alpaca's open orders and positions before trying again."
        return False

# ---------------------------------------------------------------------------
# Rule version, exposure sampling, and the live decision log
# ---------------------------------------------------------------------------
RULE_VERSION = os.environ.get("RULE_VERSION", "").strip() or "2026-11-12 pause-fix + order confirmation + data gate"

def _record_rule_version():
    """Remember when each rule version started, so the scorecard can split results by version. Idempotent."""
    vl = engine_state.setdefault('version_log', [])
    if not vl or vl[-1].get('version') != RULE_VERSION:
        vl.append({'version': RULE_VERSION, 'since': datetime.utcnow().isoformat() + 'Z'})
        del vl[:-40]
        save_state()

def _version_at(t_iso):
    """Which rule version was running when a trade was opened (None if before versioning began)."""
    try:
        t = datetime.fromisoformat(str(t_iso).replace('Z', '+00:00')).replace(tzinfo=None)
    except Exception:
        return None
    cur = None
    for v in engine_state.get('version_log', []):
        try:
            if datetime.fromisoformat(v['since'].replace('Z', '+00:00')).replace(tzinfo=None) <= t:
                cur = v['version']
        except Exception:
            continue
    return cur

def _sample_exposure():
    """Once per scan (market hours): how much of the paper account is invested. Averages are kept per day."""
    try:
        r = requests.get(f"{ALPACA_BASE_URL}/account", headers=alpaca_hdrs(), timeout=10)
        if not r.ok:
            return
        a = r.json()
        eq, lmv = float(a.get('equity', 0) or 0), abs(float(a.get('long_market_value', 0) or 0))
        if eq <= 0:
            return
        day = datetime.now(pytz.timezone('America/New_York')).strftime('%Y-%m-%d')
        ex = engine_state.setdefault('exposure_days', {})
        d = ex.setdefault(day, {'n': 0, 'sum': 0.0})
        d['n'] += 1
        d['sum'] += lmv / eq * 100.0
        for k in sorted(ex)[:-400]:
            ex.pop(k, None)
    except Exception:
        pass

def _exposure_summary():
    ex = engine_state.get('exposure_days') or {}
    if not ex:
        return None
    n = sum(v['n'] for v in ex.values())
    if not n:
        return None
    return {'avg_pct': round(sum(v['sum'] for v in ex.values()) / n, 1), 'days': len(ex), 'since': min(ex)}

def _dlog(st, conn, kind, why, sym, side, qty, price, regime=None, checks=None, signals=None):
    """Live account: one traceable record per trade attempt (signals, checks, order id, outcome, exit reason)."""
    try:
        placed = conn.get("placed") or []
        oid = placed[-1]["id"] if placed else None
        age = time.time() - float(_cust_shared.get("ts") or 0)
        d = {"t": datetime.utcnow().isoformat() + "Z", "sym": sym, "side": side, "kind": kind, "why": why,
             "qty": qty, "price": round(float(price), 2), "order_id": oid, "version": RULE_VERSION,
             "regime": (regime or {}).get("label") or (regime or {}).get("trend"), "data_age_s": round(age),
             "checks": checks or [], "signals": signals or {}, "outcome": None}
        ds = st.setdefault("decisions", [])
        if side == "sell":
            for b in ds:
                if b.get("sym") == sym and b.get("side") == "buy" and not b.get("closed"):
                    b.setdefault("exits", []).append({"t": d["t"], "kind": kind, "why": why})
                    if kind in ("stop-loss", "profit-taking (final)", "AI sell signal"):
                        b["closed"] = True
        ds.append(d)
        del ds[:-150]
    except Exception:
        pass

def _dlog_outcome(st, order_id, status, fq, avg):
    for d in st.get("decisions", []):
        if d.get("order_id") == order_id:
            d["outcome"] = {"status": status, "filled_qty": fq, "avg_price": round(avg, 4) if avg else None}

_TRACK_FINAL = {"filled", "canceled", "expired", "rejected", "done_for_day", "replaced", "stopped", "suspended"}

def _track_orders(st, conn):
    """Live account: confirm what Alpaca actually did with each submitted order, and say so in the feed."""
    placed = conn.pop("placed", [])
    tr = st.setdefault("tracked", [])
    tr.extend(x for x in placed if x.get("id"))
    keep = []
    for o in tr:
        word = "Buy" if o["side"] == "buy" else "Sell"
        if time.time() - o["t"] > 3 * 86400:
            _cust_log(st, f"❓ Could not confirm the final status of the {word.lower()} order for {o['sym']} after 3 days. Check Alpaca.")
            continue
        try:
            r = requests.get(f"{conn['base']}/orders/{o['id']}", headers=conn["hdrs"], timeout=10)
            if not r.ok:
                keep.append(o)
                continue
            j = r.json()
        except Exception:
            keep.append(o)
            continue
        status, fq = j.get("status"), float(j.get("filled_qty") or 0)
        avg = float(j.get("filled_avg_price") or 0)
        if status in _TRACK_FINAL or status == "partially_filled":
            _dlog_outcome(st, o["id"], status, fq, avg)
        if status == "filled":
            _cust_log(st, f"✅ {word} filled: {fq:.6g} {o['sym']} at an average ${avg:.2f} (${fq * avg:.2f}).")
        elif status in _TRACK_FINAL:
            if fq > 0:
                _cust_log(st, f"⚠️ {word} order for {o['sym']} ended as {status} after {fq:.6g} shares filled at ${avg:.2f}. The rest was not done.")
            else:
                _cust_log(st, f"❌ {word} order for {o['sym']} was {status}. Nothing was {'bought' if o['side'] == 'buy' else 'sold'}.")
        else:
            if status == "partially_filled" and o.get("pf") != fq:
                o["pf"] = fq
                _cust_log(st, f"⏳ {word} partly filled: {fq:.6g} {o['sym']} so far at ${avg:.2f}.")
            keep.append(o)
    st["tracked"] = keep[-60:]

def _gate_note(st, key, msg, minutes=30):
    """Say why a buy was blocked, at most once per `minutes` per reason, so the feed stays readable."""
    gn = st.setdefault("gate_notes", {})
    if time.time() - float(gn.get(key) or 0) >= minutes * 60:
        gn[key] = time.time()
        _cust_log(st, msg)

def _cust_reject(st, conn, sym, side, qty, pre=""):
    """An order Alpaca refused: say so in the feed and cool the stock down so the same refusal is not
    repeated every five minutes. A refused SELL is never put on cooldown (a stop-loss must keep retrying)."""
    _cust_log(st, pre + f"⚠️ {side.title()} of {qty} {sym} was not accepted. {conn.get('last_err') or ''}".strip())
    if side == "buy":
        st["cooldowns"].setdefault(sym, {})["buy"] = time.time()

def _cust_revoke(uid):
    """Alpaca says the token is no longer valid: stop trading for this customer."""
    now = datetime.utcnow().isoformat() + "Z"
    try:
        _sb_upsert("alpaca_connections", {"user_id": uid, "token_encrypted": None, "revoked_at": now})
        _sb_upsert("user_settings", {"user_id": uid, "engine_enabled": False, "updated_at": now})
    except Exception as e:
        logger.error(f"customer revoke failed: {e}")

def _sim_apply(st, sym, qty, side, price):
    """Practice mode only: record a pretend fill so caps, stop-loss, take-profit and cash limits
    behave next cycle exactly as they would with real holdings."""
    sim = st.get("sim")
    if not sim or price <= 0 or qty <= 0:
        return
    today = datetime.now(pytz.timezone("America/New_York")).strftime("%Y-%m-%d")
    pos = sim["pos"]
    if side == "buy":
        p = pos.get(sym) or {"qty": 0, "avg": 0.0}
        tot = p["qty"] + qty
        p["avg"] = round((p["qty"] * p["avg"] + qty * price) / tot, 4)
        p["qty"] = tot
        p["ref"], p["ref_day"] = (p.get("ref") or price) if p.get("ref_day") == today else price, today
        pos[sym] = p
        sim["cash"] = round(sim["cash"] - qty * price, 2)
    else:
        p = pos.get(sym)
        if not p:
            return
        q = min(qty, p["qty"])
        sim["realized"] = round(sim.get("realized", 0.0) + (price - p["avg"]) * q, 2)
        sim["cash"] = round(sim["cash"] + q * price, 2)
        p["qty"] -= q
        if p["qty"] <= 0:
            pos.pop(sym, None)

def _sim_overlay(st, signals, positions, cash_now, today):
    """Practice mode only: add the pretend holdings to the real ones and return (equity, last_equity, buying_power)."""
    sim = st.get("sim")
    if not sim:
        sim = st["sim"] = {"cash": round(cash_now, 2), "pos": {}, "realized": 0.0, "day": None, "day_start": None}
    held_value = 0.0
    for sym, p in list(sim["pos"].items()):
        price = float((signals.get(sym) or {}).get("price") or 0) or p["avg"]
        if p.get("ref_day") != today:
            p["ref_day"], p["ref"] = today, price
        if sym in positions:
            continue            # a real position in the same stock wins
        positions[sym] = {"symbol": sym, "qty": str(p["qty"]), "avg_entry_price": str(p["avg"]),
                          "current_price": str(price), "market_value": str(round(p["qty"] * price, 2)),
                          "unrealized_intraday_pl": str(round((price - p["ref"]) * p["qty"], 2))}
        held_value += p["qty"] * price
    equity = round(sim["cash"] + held_value, 2)
    if sim.get("day") != today:
        sim["day"], sim["day_start"] = today, equity
    return equity, float(sim["day_start"] or equity), max(0.0, sim["cash"])

def _sim_summary(st):
    sim = st.get("sim")
    if not sim:
        return None
    return {"cash": sim.get("cash"), "realized": sim.get("realized", 0.0),
            "positions": [{"symbol": k, "qty": v["qty"], "avg": v["avg"]} for k, v in sim["pos"].items()]}

# ===========================================================================
# Approval gate (live account only). With LIVE_APPROVAL=1, a BUY bigger than LIVE_APPROVAL_MIN dollars (default 50)
# is not sent. It becomes a proposal, an email goes to the owner with Approve / Decline buttons, and the order is
# placed only if she approves within LIVE_APPROVAL_MINUTES (default 30). Smaller buys, and ALL sells/stops, stay
# automatic. Email goes out through Resend (RESEND_API_KEY in Render). Off unless LIVE_APPROVAL=1.
# ===========================================================================
import hmac as _hmac, hashlib as _hashlib, secrets as _secrets, html as _html
from flask import Response as _Resp
LIVE_MAX_DATA_AGE = float(os.environ.get("LIVE_MAX_DATA_AGE", "").strip() or 900)   # seconds; older market data blocks new live buys
LIVE_APPROVAL = os.environ.get("LIVE_APPROVAL", "").strip() == "1"
LIVE_APPROVAL_MIN = float(os.environ.get("LIVE_APPROVAL_MIN", "").strip() or 50)
LIVE_APPROVAL_MINUTES = float(os.environ.get("LIVE_APPROVAL_MINUTES", "").strip() or 30)
APPROVAL_BLOCK_HOURS = 4          # after a decline or expiry, don't propose the same stock again for this long
APPROVAL_EMAIL_TO = os.environ.get("APPROVAL_EMAIL_TO", "").strip() or "pinnacleperformancetax@gmail.com"
APPROVAL_EMAIL_FROM = os.environ.get("APPROVAL_EMAIL_FROM", "").strip() or "Precision Alpha <onboarding@resend.dev>"
APPROVAL_BASE_URL = (os.environ.get("APPROVAL_BASE_URL", "").strip() or "https://api.precisionalphaai.com").rstrip("/")
approvals = {"items": {}, "blocked": {}, "lock": threading.Lock()}

def _appr_token(pid):
    key = (os.environ.get("APPROVAL_SECRET", "").strip() or LIVE_SECRET or "x").encode()
    return _hmac.new(key, pid.encode(), _hashlib.sha256).hexdigest()[:32]

def _appr_send_email(it):
    key = os.environ.get("RESEND_API_KEY", "").strip()
    if not key:
        return False, "RESEND_API_KEY is not set in Render"
    link = f"{APPROVAL_BASE_URL}/approve/{it['id']}?t={_appr_token(it['id'])}"
    body = (f"<div style='font-family:Arial,sans-serif;max-width:480px'>"
            f"<h2>Buy {_html.escape(it['sym'])}? ${it['dollars']:.2f}</h2>"
            f"<p>Price about ${it['price']:.2f}. {it['agreeing']} of {it['total']} signals agree.<br>"
            f"Live account. Expires in {int(LIVE_APPROVAL_MINUTES)} minutes; nothing is bought unless you approve.</p>"
            f"<p><a href='{link}' style='background:#1a7f37;color:#fff;padding:12px 22px;border-radius:6px;text-decoration:none'>Review and decide</a></p>"
            f"</div>")
    try:
        r = requests.post("https://api.resend.com/emails", timeout=10,
                          headers={"Authorization": f"Bearer {key}", "Content-Type": "application/json"},
                          json={"from": APPROVAL_EMAIL_FROM, "to": [APPROVAL_EMAIL_TO],
                                "subject": f"Approve buy: {it['sym']} ${it['dollars']:.0f}", "html": body})
        return (True, "") if r.ok else (False, f"email service said {r.status_code}: {r.text[:100]}")
    except Exception as e:
        return False, f"email failed ({type(e).__name__})"

def approval_propose(st, pre, sym, dollars, price, agreeing, total):
    """Queue a big live buy for approval. Returns True if a proposal exists (new or already waiting)."""
    now = time.time()
    with approvals["lock"]:
        for it in approvals["items"].values():
            if it["sym"] == sym and it["status"] == "pending":
                if now < it["expires"]:
                    return True
                it["status"] = "expired"          # no answer in time: drop it and don't ask again for a while
                approvals["blocked"][sym] = now
        if now - approvals["blocked"].get(sym, 0) < APPROVAL_BLOCK_HOURS * 3600:
            return True
        it = {"id": _secrets.token_hex(6), "sym": sym, "dollars": float(dollars), "price": float(price), "agreeing": agreeing,
              "total": total, "created": now, "expires": now + LIVE_APPROVAL_MINUTES * 60, "status": "pending"}
        approvals["items"][it["id"]] = it
        for k in [k for k, v in approvals["items"].items() if now - v["created"] > 86400]:
            approvals["items"].pop(k, None)
    ok, why = _appr_send_email(it)
    if ok:
        _cust_log(st, f"📨 Waiting for your OK: buy ${dollars:.2f} of {sym} at about ${price:.2f}. Email sent; expires in {int(LIVE_APPROVAL_MINUTES)} min.")
    else:
        _cust_log(st, f"⚠️ Wanted to buy ${dollars:.2f} of {sym} but could not email you ({why}). Not bought.")
    return True

def _appr_log(msg):
    try:
        uid = _live_state_uid()
        if uid:
            st = _cust_state_load(uid)
            _cust_log(st, msg)
            _cust_state_save(uid, st)
    except Exception:
        pass

def approval_execute(it):
    """Run when the owner approves. Re-checks the live limits, then places the order. Returns (ok, message)."""
    sym, dollars = it["sym"], it["dollars"]
    if time.time() > it["expires"]:
        return False, "This request expired, so nothing was bought."
    if not is_market_hours():
        return False, "The market is closed right now, so nothing was bought."
    if live_engine.get("paused") or not _live_ready():
        return False, "Live trading is paused, so nothing was bought."
    conn = live_conn()
    try:
        uid = _live_state_uid()
        st = _cust_state_load(uid) if uid else {}
        if (st.get("breaker") or {}).get("tripped"):
            return False, "The loss circuit breaker is on, so nothing was bought."
        a = requests.get(f"{conn['base']}/account", headers=conn["hdrs"], timeout=10).json()
        pos = requests.get(f"{conn['base']}/positions", headers=conn["hdrs"], timeout=10).json()
        pos = pos if isinstance(pos, list) else []
        invested = sum(float(p.get("market_value", 0) or 0) for p in pos)
        cur = sum(float(p.get("market_value", 0) or 0) for p in pos if p.get("symbol") == sym)
        if invested + dollars > LIVE_CAPS["max_invested"] + 0.01:
            return False, f"That would go over the ${LIVE_CAPS['max_invested']:g} total-invested limit, so nothing was bought."
        if cur + dollars > LIVE_CAPS["max_position"] + 0.01:
            return False, f"That would go over the ${LIVE_CAPS['max_position']:g} per-stock limit, so nothing was bought."
        if float(a.get("buying_power", 0) or 0) < dollars:
            return False, "Not enough buying power, so nothing was bought."
        sigp = (_cust_shared.get("signals") or {}).get(sym, {}).get("price")
        if sigp and it["price"] and abs(float(sigp) - it["price"]) / it["price"] > 0.03:
            return False, f"{sym} moved more than 3% since the request, so nothing was bought."
    except Exception as e:
        return False, f"Could not check the account ({type(e).__name__}), so nothing was bought."
    if LIVE_FRACTIONAL:
        ok = _cust_order(conn, sym, round(dollars / it["price"], 6), "buy", notional=dollars)
    else:
        qty = max(1, int(dollars / it["price"]))
        ok = _cust_order(conn, sym, qty, "buy")
    if ok:
        _appr_log(f"🟢 You approved: bought ${dollars:.2f} of {sym} at about ${it['price']:.2f}.")
        return True, f"Done. Order sent: ${dollars:.2f} of {sym}."
    return False, f"Alpaca did not accept the order. {conn.get('last_err') or ''}"

def _appr_page(title, msg, buttons=""):
    h = (f"<!doctype html><meta name=viewport content='width=device-width,initial-scale=1'><title>{_html.escape(title)}</title>"
         f"<body style='font-family:Arial,sans-serif;max-width:440px;margin:40px auto;padding:0 16px'>"
         f"<h2>{_html.escape(title)}</h2><p>{msg}</p>{buttons}</body>")
    return _Resp(h, mimetype="text/html")

@app.route("/approve/<pid>", methods=["GET", "POST"])
def approve_route(pid):
    it = approvals["items"].get(pid)
    t = request.args.get("t", "") or request.form.get("t", "")
    if not it or not _hmac.compare_digest(t, _appr_token(pid)):
        return _appr_page("Not found", "This link is not valid or the server restarted. Nothing was bought."), 404
    if request.method == "GET":
        if it["status"] != "pending" or time.time() > it["expires"]:
            return _appr_page(f"{it['sym']}: closed", "This request already ran or expired. Nothing more will happen.")
        left = max(0, int((it["expires"] - time.time()) / 60))
        btn = (f"<form method=post style='display:inline'><input type=hidden name=t value='{t}'>"
               f"<button name=a value=yes style='background:#1a7f37;color:#fff;border:0;padding:14px 26px;border-radius:6px;font-size:16px'>Approve</button> "
               f"<button name=a value=no style='background:#b42318;color:#fff;border:0;padding:14px 26px;border-radius:6px;font-size:16px'>Decline</button></form>")
        return _appr_page(f"Buy {it['sym']}?", f"${it['dollars']:.2f} at about ${it['price']:.2f} in your live account.<br>"
                          f"{it['agreeing']} of {it['total']} signals agree. About {left} min left.", btn)
    with approvals["lock"]:
        if it["status"] != "pending":
            return _appr_page(f"{it['sym']}: already {it['status']}", "Nothing more will happen.")
        yes = request.form.get("a") == "yes"
        it["status"] = "running" if yes else "declined"
        if not yes:
            approvals["blocked"][it["sym"]] = time.time()
    if not yes:
        _appr_log(f"✋ You declined the buy of {it['sym']}. Not bought.")
        return _appr_page("Declined", f"{_html.escape(it['sym'])} will not be bought. The app will not suggest it again for {APPROVAL_BLOCK_HOURS} hours.")
    ok, msg = approval_execute(it)
    it["status"] = "approved" if ok else "failed"
    approvals["blocked"][it["sym"]] = time.time()
    if not ok:
        _appr_log(f"⚠️ Approved buy of {it['sym']} did not go through: {msg}")
    return _appr_page("Approved" if ok else "Not bought", _html.escape(msg))

def run_customer_cycle(uid, token, level, regime, signals, conn=None, caps=None, no_new_buys=False):
    """One pass for one customer on their own paper account. no_new_buys=True (live Pause): sells, stops and exits still run."""
    r, offset = _cust_rules(level)
    conn = conn or _cust_conn(token)
    H = conn["hdrs"]
    LV = bool(caps) and not conn.get("dry")        # live account: wording says "submitted" until Alpaca confirms the fill
    def W(done, sub):
        return sub if LV else done
    pre = "(practice run, no order sent) " if conn.get("dry") else ""
    if caps:   # extra hard limits for the owner's live-money account
        r["maxDailyLoss"] = min(r["maxDailyLoss"], caps["max_daily_loss"])
    st = _cust_state_load(uid)
    today = datetime.now(pytz.timezone("America/New_York")).strftime("%Y-%m-%d")
    if bool(st.get("dry")) != bool(conn.get("dry")):
        # switching between practice and real: forget notes made by pretend trades
        st["cooldowns"], st["scale_state"], st["dry"] = {}, {}, bool(conn.get("dry"))
        st["sim"] = None
        st["breaker"] = None
    if st.get("day") != today:
        st["day"] = today; st["limit_logged"] = False
    st["last_scan"] = datetime.utcnow().isoformat() + "Z"
    try:
        ar = requests.get(f"{conn['base']}/account", headers=H, timeout=10)
        if ar.status_code in (401, 403):
            if caps:
                live_engine["paused"] = True
                live_engine["last_error"] = "Alpaca rejected the live keys. Live trading paused."
            else:
                _cust_revoke(uid)
            return
        if not ar.ok:
            if caps:
                _gate_note(st, "acct", f"⚠️ Could not read your Alpaca account (HTTP {ar.status_code}), so nothing was traded this cycle.")
            return
        acct = ar.json()
        blocked = bool(acct.get("trading_blocked") or acct.get("account_blocked"))
        if blocked:
            if not st.get("blocked_logged"):
                st["blocked_logged"] = True
                _cust_log(st, "⚠️ Alpaca says trading is blocked on this account. Nothing was traded.")
            return
        st["blocked_logged"] = False
        # Cash account (no margin): never re-spend TODAY's sale proceeds. Buying with money that has not
        # settled and then selling that new position before it settles is a "good faith violation".
        cash_now = float(acct.get("cash", 0) or 0)
        cash_acct = bool(caps) and float(acct.get("multiplier", 1) or 1) <= 1
        if cash_acct and st.get("cash_day") != today:
            st["cash_day"], st["cash_start"], st["day_spend"] = today, cash_now, 0.0
        equity, last_equity = float(acct.get("equity", 0)), float(acct.get("last_equity", 0) or 0)
        buying_power = float(acct.get("buying_power", 0) or 0)
        pr = requests.get(f"{conn['base']}/positions", headers=H, timeout=10)
        orr = requests.get(f"{conn['base']}/orders?status=open&limit=200", headers=H, timeout=10)
        if not pr.ok or not orr.ok:
            if caps:
                _gate_note(st, "pos", "⚠️ Could not confirm your current Alpaca positions and open orders, so nothing was traded this cycle (no buys, sells or stops).")
            return
        positions = {p["symbol"]: p for p in pr.json()}
        if conn.get("dry"):
            equity, last_equity, buying_power = _sim_overlay(st, signals, positions, cash_now, today)
        frac = bool(caps) and LIVE_FRACTIONAL      # live account only, and only when switched on
        pend_buy, pend_sell = {}, {}
        for o in orr.json():
            q = float(o.get("qty") or 0)
            if not q and o.get("notional"):
                _px = float((signals.get(o.get("symbol")) or {}).get("price") or 0)
                q = float(o["notional"]) / _px if _px > 0 else 0.0
            if not frac:
                q = int(q)
            d = pend_buy if o.get("side") == "buy" else pend_sell
            d[o.get("symbol")] = d.get(o.get("symbol"), 0) + q

        # 1) Sells first, always (stop-loss and profit-taking are never blocked)
        for sym, pos in positions.items():
            qf = float(pos.get("qty", 0))
            if qf <= 0:
                continue
            qty = (int(qf * 1e6) / 1e6) if frac else int(qf)
            if qty <= pend_sell.get(sym, 0):
                continue
            price, entry = float(pos.get("current_price", 0)), float(pos.get("avg_entry_price", 0))
            if entry <= 0 or price <= 0:
                continue
            pct = (price - entry) / entry * 100
            if pct <= -r["maxLossPct"]:
                if _cust_order(conn, sym, qty, "sell"):
                    if conn.get("dry"): _sim_apply(st, sym, qty, "sell", price)
                    st["cooldowns"].setdefault(sym, {})["sell"] = time.time(); st["scale_state"].pop(sym, None)
                    _cust_log(st, pre + f"🛑 {W('Sold', 'Sell submitted:')} {qty} {sym}. It fell {abs(pct):.1f}%, past your {r['maxLossPct']}% stop-loss.")
                    if LV: _dlog(st, conn, "stop-loss", f"fell {abs(pct):.1f}% (limit {r['maxLossPct']}%)", sym, "sell", qty, price, regime)
                else:
                    _cust_reject(st, conn, sym, "sell", qty, pre)
                continue
            ss = st["scale_state"].setdefault(sym, {"origin_qty": qty, "tiers_hit": [False, False]})
            if qty > ss["origin_qty"]:
                ss["origin_qty"], ss["tiers_hit"] = qty, [False, False]
            acted = False
            for i, (tp, fr) in enumerate([(r["scaleOutTier1Pct"], r["scaleOutTier1Frac"]), (r["scaleOutTier2Pct"], r["scaleOutTier2Frac"])]):
                if ss["tiers_hit"][i] or pct < tp:
                    continue
                if frac:
                    sq = min(qty, round(ss["origin_qty"] * fr, 6))
                    if sq * price < 1 or (qty - sq) * price < 1:
                        sq = qty          # too small to split: sell it all
                else:
                    sq = min(qty, max(1, round(ss["origin_qty"] * fr)))
                if _cust_order(conn, sym, sq, "sell"):
                    if conn.get("dry"): _sim_apply(st, sym, sq, "sell", price)
                    ss["tiers_hit"][i] = True
                    st["cooldowns"].setdefault(sym, {})["sell"] = time.time()
                    _cust_log(st, pre + f"💰 {W('Sold', 'Sell submitted:')} {sq} {sym} to lock in a gain (+{pct:.1f}%).")
                    if LV: _dlog(st, conn, "profit-taking", f"tier {i + 1} reached: +{pct:.1f}%", sym, "sell", sq, price, regime)
                else:
                    _cust_reject(st, conn, sym, "sell", sq, pre)
                acted = True
                break
            if not acted and pct >= r["scaleOutTier3Pct"]:
                if _cust_order(conn, sym, qty, "sell"):
                    if conn.get("dry"): _sim_apply(st, sym, qty, "sell", price)
                    st["cooldowns"].setdefault(sym, {})["sell"] = time.time(); st["scale_state"].pop(sym, None)
                    _cust_log(st, pre + f"💰 {W('Sold', 'Sell submitted:')} the remaining {qty} {sym} at +{pct:.1f}%.")
                    if LV: _dlog(st, conn, "profit-taking (final)", f"final tier reached: +{pct:.1f}%", sym, "sell", qty, price, regime)
                else:
                    _cust_reject(st, conn, sym, "sell", qty, pre)
        for s in [s for s in st["scale_state"] if s not in positions]:
            st["scale_state"].pop(s, None)

        # 2) New buys / AI sell signals, one trade per cycle, with the daily loss limit
        day_pl = equity - last_equity if last_equity > 0 else 0.0
        limit_hit = day_pl <= -r["maxDailyLoss"]
        if caps:   # owner's live account only: drawdown circuit breaker (latched until the owner resumes)
            br = st.get("breaker") or {}
            if live_engine.get("breaker_reset"):
                live_engine["breaker_reset"] = False
                if br.get("tripped"):
                    _cust_log(st, pre + "✅ Circuit breaker reset by you. New buys are allowed again.")
                br = {}
            if equity > 0:
                br["peak"] = max(float(br.get("peak") or 0), equity)
                floor = br["peak"] * (1 - LIVE_MAX_DRAWDOWN_PCT / 100.0)
                if not br.get("tripped") and equity <= floor:
                    br.update({"tripped": True, "tripped_at": datetime.utcnow().isoformat() + "Z", "equity_at_trip": round(equity, 2)})
                    _cust_log(st, pre + f"🚨 CIRCUIT BREAKER: account value ${equity:.2f} is {LIVE_MAX_DRAWDOWN_PCT:g}% or more below its high of ${br['peak']:.2f}. No new buys until you press Resume buying. Selling to protect money stays active.")
            st["breaker"] = br
            if br.get("tripped"):
                limit_hit = True
        block_buys = False
        if caps:
            age = time.time() - float(_cust_shared.get("ts") or 0)
            if no_new_buys:
                block_buys = True
                _gate_note(st, "paused", "⏸ New buys are paused. Stops, profit-taking and AI sells keep managing your open positions.", minutes=240)
            elif age > LIVE_MAX_DATA_AGE:
                block_buys = True
                _gate_note(st, "stale", f"⛔ Buy skipped: market data is {age / 60:.0f} minutes old (limit {LIVE_MAX_DATA_AGE / 60:.0f}). Sells and stops still run.")
        if limit_hit and not st.get("limit_logged"):
            st["limit_logged"] = True
            _cust_log(st, pre + f"🔴 Daily loss limit reached (${day_pl:.2f}). No new buys today. Selling to protect gains stays active.")
        for sym in MARKET_SCAN_LIST:
            sig = signals.get(sym)
            if not sig:
                continue
            ai, price = sig["ai"], sig["price"]
            conf, vol, sync = ai.get("confidence", 0), ai.get("volatility", 100), ai.get("sync", 0)
            side = ai.get("side", "buy")
            if conf < r["minConfidence"] or vol > r["maxVolatility"] or sync < r["minSyncScore"]:
                continue
            held = (float(positions[sym]["qty"]) if frac else int(float(positions[sym]["qty"]))) if sym in positions else 0
            if held < 0:
                continue
            buy_dollars = None
            if side == "buy":
                if limit_hit or block_buys:
                    continue
                if not price or price <= 0:
                    continue
                required, out_of = _cust_conf_required(regime, offset)
                bear_test = False
                if required is None and caps and LIVE_BEAR_TEST:
                    # test mode: use the normal-market bar, but with the tiny size limits applied below
                    required, out_of = _cust_conf_required({"trend": "bull", "volatility": "normal"}, offset)
                    bear_test = True
                if required is None:
                    continue
                signals_all = list(sig["base"]) + [("ai", True)]  # side/conf/vol/sync already cleared above with THIS customer's rules
                agreeing, total = sum(1 for _, ok in signals_all if ok), len(signals_all)
                if agreeing < min(required, total):
                    continue
                cur = held + pend_buy.get(sym, 0)
                if not frac and cur >= r["maxSharesPerStock"]:
                    continue
                if _cust_cooldown_left(st, sym, "sell", r["cooldownMinutes"]) > 0:
                    continue
                if _cust_cooldown_left(st, sym, "buy", r["cooldownMinutes"]) > 0:
                    continue          # just bought this one: no stacking more shares within the cooldown
                if sym in positions and r.get("maxDailyLossPerStock"):
                    if float(positions[sym].get("unrealized_intraday_pl", 0) or 0) <= -r["maxDailyLossPerStock"]:
                        continue
                if not frac and buying_power < price:
                    continue
                if cash_acct and not frac and st.get("day_spend", 0.0) + price > st.get("cash_start", 0.0):
                    continue          # would spend money from today's sales (not settled yet)
                if caps:
                    # near-close cutoff: no NEW live buys in the last N minutes, so fewer positions are
                    # carried overnight into a gap. Stops, profit-taking and AI sells keep working.
                    if LIVE_NO_BUY_LAST_MINUTES > 0 and _minutes_to_close() < LIVE_NO_BUY_LAST_MINUTES:
                        continue
                    if LIVE_NO_BUY_AFTER_MIN is not None and _paper_buy_cutoff_passed(cutoff=LIVE_NO_BUY_AFTER_MIN):
                        continue          # live account: same noon cutoff as paper (afternoon buys have lost money)
                    if not frac and price > caps["max_price"]:
                        continue
                    if not frac and (cur + 1) * price > caps["max_position"]:
                        continue
                    invested = sum(float(p.get("market_value", 0) or 0) for p in positions.values())
                    invested += sum(q * (signals.get(s2, {}).get("price", 0)) for s2, q in pend_buy.items())
                    if not frac and invested + price > caps["max_invested"]:
                        continue
                    if frac:
                        room = [LIVE_FRAC_CHUNK, caps["max_position"] - cur * price, caps["max_invested"] - invested, buying_power]
                        if cash_acct:
                            room.append(st.get("cash_start", 0.0) - st.get("day_spend", 0.0))
                        if bear_test:
                            if cur > 0:
                                continue
                            room.append(LIVE_BEAR_MAX_INVESTED - invested)
                        buy_dollars = round(min(room), 2)
                        if buy_dollars < 5:
                            continue          # not enough room for a worthwhile buy
                    if bear_test and not frac:
                        if cur >= 1 or invested + price > LIVE_BEAR_MAX_INVESTED:
                            continue
                    if bear_test:
                        if st.get("bear_logged_day") != today:
                            st["bear_logged_day"] = today
                            _cust_log(st, pre + f"🧪 Bear-market TEST MODE: market is trending down, but test buys are allowed (1 share per stock, up to ${LIVE_BEAR_MAX_INVESTED:g} invested).")
                    # small-account day-trade guard (margin accounts under $25k): stop buying before the limit
                    try:
                        if float(acct.get("multiplier", 1) or 1) > 1 and equity < 25000 and int(acct.get("daytrade_count", 0) or 0) >= 2:
                            continue
                        if acct.get("pattern_day_trader") and equity < 25000:
                            continue
                    except Exception:
                        pass
            else:
                if held - pend_sell.get(sym, 0) <= 0:
                    continue
                if _cust_cooldown_left(st, sym, "buy", r["cooldownMinutes"]) > 0:
                    continue
                if _cust_cooldown_left(st, sym, "sell", r["cooldownMinutes"]) > 0:
                    continue          # just sold this one: no dumping the rest within the cooldown
                if caps and _cust_cooldown_left(st, sym, "buy", LIVE_MIN_HOLD_MINUTES) > 0:
                    continue          # live account: hold a while before an AI sell signal can close it
            if not is_market_hours():
                break
            if frac and side == "buy":
                order_qty = round(buy_dollars / price, 6)
            elif frac:
                order_qty = int((held - pend_sell.get(sym, 0)) * 1e6) / 1e6     # AI sell: close the whole position
                if order_qty <= 0:
                    continue
            else:
                order_qty = 1
            if caps and side == "buy" and LIVE_APPROVAL and not conn.get("dry"):
                _est = buy_dollars if frac else price
                if _est > LIVE_APPROVAL_MIN:
                    approval_propose(st, pre, sym, _est, price, agreeing, total)
                    continue          # wait for the owner; smaller buys on other stocks may still go through
            if _cust_order(conn, sym, order_qty, side, notional=buy_dollars if (frac and side == "buy") else None):
                if conn.get("dry"): _sim_apply(st, sym, order_qty, side, price)
                st["cooldowns"].setdefault(sym, {})[side] = time.time()
                if LV and side == "buy":
                    _inv = invested if caps else 0
                    _dlog(st, conn, "buy signal", f"{agreeing} of {total} signals agreed", sym, "buy", (buy_dollars if frac else order_qty), price, regime,
                          checks=["data fresh: " + str(round(time.time() - float(_cust_shared.get('ts') or 0))) + "s old (limit " + str(round(LIVE_MAX_DATA_AGE)) + "s)",
                                  "positions and open orders read from Alpaca", "circuit breaker OK", "daily loss limit OK",
                                  "no cooldown or duplicate order pending",
                                  "room: invested $" + format(_inv, ".2f") + " of $" + format(caps["max_invested"], "g") + ", per stock cap $" + format(caps["max_position"], "g"),
                                  "market regime: " + str((regime or {}).get("label") or (regime or {}).get("trend") or "unknown") + (" (bear-test mode)" if bear_test else "")],
                          signals={"agreeing": agreeing, "total": total, "needed": required,
                                   "base": [[n, bool(ok)] for n, ok in sig["base"]], "ai": {"confidence": conf, "volatility": vol, "sync": sync}})
                elif LV:
                    _dlog(st, conn, "AI sell signal", "AI sell signal after the minimum hold", sym, "sell", order_qty, price, regime,
                          signals={"ai": {"confidence": conf, "volatility": vol, "sync": sync}})
                if side == "buy" and cash_acct:
                    st["day_spend"] = round(st.get("day_spend", 0.0) + (buy_dollars if frac else price), 2)
                if side == "buy" and frac:
                    _cust_log(st, pre + f"🟢 {W('Bought', 'Buy submitted:')} ${buy_dollars:.2f} of {sym} (about {order_qty:.4f} shares at ${price:.2f}). {agreeing} of {total} signals agreed.")
                elif side == "buy":
                    _cust_log(st, pre + f"🟢 {W('Bought', 'Buy submitted:')} 1 {sym} at about ${price:.2f}. {agreeing} of {total} signals agreed.")
                elif frac:
                    _cust_log(st, pre + f"🔴 {W('Sold', 'Sell submitted:')} all {order_qty:.4f} {sym} at about ${price:.2f} on an AI sell signal.")
                else:
                    _cust_log(st, pre + f"🔴 {W('Sold', 'Sell submitted:')} 1 {sym} at about ${price:.2f} on an AI sell signal.")
            else:
                _cust_reject(st, conn, sym, side, order_qty, pre)
            break
    except Exception as e:
        logger.error(f"customer cycle failed for {uid}: {type(e).__name__}: {str(e)[:120]}")
    finally:
        if caps and not conn.get("dry"):
            try:
                _track_orders(st, conn)
            except Exception as e:
                logger.error(f"order tracking failed: {type(e).__name__}: {str(e)[:100]}")
        _cust_state_save(uid, st)

def customer_engine_cycle():
    """Find customers who are on, run one shared AI scan, then one cycle per customer."""
    if customer_engine["paused"] or not (SUPABASE_URL and SUPABASE_SERVICE_KEY):
        return
    rows = _sb_rows("user_settings", {"engine_enabled": "eq.true", "select": "user_id,risk_level"})
    customer_engine["last_users"] = len(rows)
    if not rows or not is_market_hours():
        return
    ready = []
    for row in rows:
        uid = row["user_id"]
        try:
            conn = _sb_rows("alpaca_connections", {"user_id": f"eq.{uid}", "select": "env,revoked_at"})
            if not conn or conn[0].get("revoked_at") or conn[0].get("env") != "paper":
                continue          # paper accounts only, and only while connected
            token = get_user_alpaca_token(uid)
            if token:
                ready.append((uid, token, row.get("risk_level") or "balanced"))
        except Exception as e:
            logger.error(f"customer lookup failed: {e}")
    if not ready:
        return
    _cust_refresh_shared()
    for uid, token, level in ready:
        if customer_engine["paused"]:
            break
        run_customer_cycle(uid, token, level, _cust_shared["regime"] or {}, _cust_shared["signals"])
    customer_engine["last_cycle"] = datetime.utcnow().isoformat() + "Z"

def customer_engine_loop():
    customer_engine["running"] = True
    while True:
        try:
            customer_engine_cycle()
            customer_engine["last_error"] = ""
        except Exception as e:
            customer_engine["last_error"] = f"{type(e).__name__}: {str(e)[:120]}"
            logger.error(f"customer engine error: {customer_engine['last_error']}")
        time.sleep(300)

def _cust_overview(uid, token=None, conn=None):
    """An account at a glance (read-only). Returns a dict, or None if Alpaca can't be reached."""
    conn = conn or _cust_conn(token)
    H, base = conn["hdrs"], conn["base"]
    ar = requests.get(f"{base}/account", headers=H, timeout=10)
    if ar.status_code in (401, 403):
        return {"token_invalid": True}
    pr = requests.get(f"{base}/positions", headers=H, timeout=10)
    if not ar.ok or not pr.ok:
        return None
    a = ar.json()
    equity, last = float(a.get("equity", 0) or 0), float(a.get("last_equity", 0) or 0)
    pos = []
    for p in pr.json():
        try:
            pos.append({"symbol": p["symbol"], "qty": float(p["qty"]), "entry": round(float(p["avg_entry_price"]), 2),
                        "price": round(float(p["current_price"]), 2), "pl": round(float(p.get("unrealized_pl", 0) or 0), 2)})
        except Exception:
            continue
    return {"equity": round(equity, 2), "day_pl": round(equity - last, 2) if last > 0 else 0.0,
            "buying_power": round(float(a.get("buying_power", 0) or 0), 2), "positions": pos}

@app.route("/api/me/overview")
def my_overview():
    u = _confirmed_user()
    if not u:
        return jsonify({"error": "login required"}), 401
    try:
        token = get_user_alpaca_token(u["id"])
    except Exception:
        token = None
    if not token:
        return jsonify({"error": "not connected"}), 409
    try:
        ov = _cust_overview(u["id"], token)
    except Exception:
        ov = None
    if ov is None:
        return jsonify({"error": "Alpaca is not answering right now"}), 502
    if ov.get("token_invalid"):
        _cust_revoke(u["id"])
        return jsonify({"error": "Alpaca no longer allows access. Please reconnect."}), 409
    st = _cust_state_load(u["id"])
    ov["feed"] = (st.get("feed") or [])[:20]
    ov["last_scan"] = st.get("last_scan")
    return jsonify(ov)

@app.route("/api/me/engine")
def my_engine_status():
    u = _confirmed_user()
    if not u:
        return jsonify({"error": "login required"}), 401
    st = _cust_state_load(u["id"]) if (SUPABASE_URL and SUPABASE_SERVICE_KEY) else {}
    return jsonify({"available": CUSTOMER_ENGINE_ENABLED, "paused": customer_engine["paused"],
                    "feed": (st.get("feed") or [])[:20], "last_scan": st.get("last_scan")})

@app.route("/api/customer-engine/status")
@require_api_key
def customer_engine_status():
    return jsonify({"enabled": CUSTOMER_ENGINE_ENABLED, **customer_engine, "shared_symbols": len(_cust_shared["signals"])})

@app.route("/api/customer-engine/pause", methods=["POST"])
@require_api_key
def customer_engine_pause():
    customer_engine["paused"] = True
    return jsonify({"ok": True, "paused": True})

@app.route("/api/customer-engine/resume", methods=["POST"])
@require_api_key
def customer_engine_resume():
    customer_engine["paused"] = False
    return jsonify({"ok": True, "paused": False})

# ===========================================================================
# Live engine: the OWNER's own real-money Alpaca account (separate from the paper
# engine and from customers). Off unless LIVE_ENGINE=1 AND live keys are set.
# Starts in PRACTICE mode (LIVE_DRY_RUN defaults ON): it decides and logs what it
# WOULD do but sends no orders, until you set LIVE_DRY_RUN=0 in Render.
# Hard caps (change in Render, no code needed):
#   LIVE_MAX_INVESTED (400)  LIVE_MAX_POSITION (100)  LIVE_MAX_PRICE (100)  LIVE_MAX_DAILY_LOSS (15)
#   LIVE_RISK_LEVEL (balanced)
# ===========================================================================
LIVE_BASE = "https://api.alpaca.markets/v2"
LIVE_ENGINE_ENABLED = os.environ.get("LIVE_ENGINE", "").strip() == "1"
LIVE_KEY = os.environ.get("LIVE_ALPACA_KEY", "").strip()
LIVE_SECRET = os.environ.get("LIVE_ALPACA_SECRET", "").strip()
LIVE_DRY_RUN = os.environ.get("LIVE_DRY_RUN", "1").strip() != "0"

def _live_num(name, default):
    try:
        v = float(os.environ.get(name, "").strip() or default)
        return v if v > 0 else float(default)
    except Exception:
        return float(default)

LIVE_CAPS = {"max_invested": _live_num("LIVE_MAX_INVESTED", 250), "max_position": _live_num("LIVE_MAX_POSITION", 100),
             "max_price": _live_num("LIVE_MAX_PRICE", 100), "max_daily_loss": _live_num("LIVE_MAX_DAILY_LOSS", 10)}
# Drawdown circuit breaker: if the live account falls this % below its highest value, new buys stop
# (sells and stop-losses keep working) until the owner presses "Resume buying" on the dashboard.
LIVE_MAX_DRAWDOWN_PCT = _live_num("LIVE_MAX_DRAWDOWN_PCT", 5)
# Minimum hold: the live account will not sell a stock on an AI "sell" signal until it has held it at least
# this many minutes (stop-loss and profit-taking sales are never delayed). Cuts small in-and-out trades.
LIVE_MIN_HOLD_MINUTES = _live_num("LIVE_MIN_HOLD_MINUTES", 120)
# Near-close cutoff: no new live buys in the last N minutes before the close (0 turns it off).
try:
    LIVE_NO_BUY_LAST_MINUTES = max(0.0, float(os.environ.get("LIVE_NO_BUY_LAST_MINUTES", "").strip() or 60))
except Exception:
    LIVE_NO_BUY_LAST_MINUTES = 60.0
# Bear-market test mode (OFF by default): lets the LIVE account buy while the S&P is below its 20-day average,
# but only 1 share per stock and no more than LIVE_BEAR_MAX_INVESTED dollars invested in total. Meant for a short
# real-order plumbing test. Turn on with LIVE_BEAR_TEST=1 in Render; remove it (or set 0) to turn it off.
LIVE_BEAR_TEST = os.environ.get("LIVE_BEAR_TEST", "").strip() == "1"
LIVE_BEAR_MAX_INVESTED = _live_num("LIVE_BEAR_MAX_INVESTED", 100)
# Live account noon cutoff: same rule as the paper engine (no NEW buys after this time, New York time; default
# 12:00 PM). Stops, profit-taking and AI sells keep running. Off with LIVE_NO_BUY_AFTER=off, or e.g. 13:30.
LIVE_NO_BUY_AFTER_MIN = _parse_cutoff_minutes(os.environ.get("LIVE_NO_BUY_AFTER"))
# Fractional shares for the LIVE account (OFF by default; set LIVE_FRACTIONAL=1 in Render to turn on). Buys become
# dollar amounts (LIVE_FRAC_CHUNK, default $40) instead of 1 whole share, so the $700 can spread over many stocks and
# the share-price cap no longer applies. Dollar caps (invested / per-stock) still apply. AI sells close the whole
# position. Paper and customer accounts are never affected.
LIVE_FRACTIONAL = os.environ.get("LIVE_FRACTIONAL", "").strip() == "1"
LIVE_FRAC_CHUNK = _live_num("LIVE_FRAC_CHUNK", 40)
LIVE_RISK = os.environ.get("LIVE_RISK_LEVEL", "balanced").strip().lower()
if LIVE_RISK not in RISK_PROFILES:
    LIVE_RISK = "balanced"
live_engine = {"paused": False, "last_cycle": "", "last_error": "", "running": False, "breaker_reset": False}
_live_uid = {"v": None}

def _live_ready():
    return bool(LIVE_ENGINE_ENABLED and LIVE_KEY and LIVE_SECRET)

def live_conn():
    return {"base": LIVE_BASE, "dry": LIVE_DRY_RUN,
            "hdrs": {"APCA-API-KEY-ID": LIVE_KEY, "APCA-API-SECRET-KEY": LIVE_SECRET, "Content-Type": "application/json"}}

def _live_state_uid():
    """Where the live engine keeps its notes (cooldowns, activity feed): the owner's own user row."""
    if _live_uid["v"]:
        return _live_uid["v"]
    rows = _sb_rows("profiles", {"email": f"eq.{OWNER_EMAIL}", "select": "user_id"})
    if rows:
        _live_uid["v"] = rows[0]["user_id"]
    return _live_uid["v"]

def live_engine_cycle():
    # Pause now means "no new buys": the cycle still runs so stops, profit-taking and AI sells keep managing open positions.
    if not _live_ready() or not (SUPABASE_URL and SUPABASE_SERVICE_KEY):
        return
    if not is_market_hours():
        return
    uid = _live_state_uid()
    if not uid:
        live_engine["last_error"] = "Owner profile not found, live engine idle."
        return
    _cust_refresh_shared()
    run_customer_cycle(uid, None, LIVE_RISK, _cust_shared["regime"] or {}, _cust_shared["signals"], conn=live_conn(), caps=LIVE_CAPS, no_new_buys=live_engine["paused"])
    live_engine["last_cycle"] = datetime.utcnow().isoformat() + "Z"

def live_engine_loop():
    live_engine["running"] = True
    while True:
        try:
            live_engine_cycle()
        except Exception as e:
            live_engine["last_error"] = f"{type(e).__name__}: {str(e)[:120]}"
            logger.error(f"live engine error: {live_engine['last_error']}")
        time.sleep(300)

@app.route("/api/live/decisions")
@require_api_key
def live_decisions():
    """Read-only: the live account's decision log (newest first)."""
    try:
        uid = _live_state_uid()
        st = _cust_state_load(uid) if uid else {}
        return jsonify({"version": RULE_VERSION, "decisions": list(reversed(st.get("decisions", [])))[:60]})
    except Exception as e:
        return _safe_err(e)

@app.route("/api/live/status")
@require_api_key
def live_status():
    out = {"enabled": LIVE_ENGINE_ENABLED, "keys_set": bool(LIVE_KEY and LIVE_SECRET), "practice_mode": LIVE_DRY_RUN,
           "paused": live_engine["paused"], "risk_level": LIVE_RISK, "caps": LIVE_CAPS, "min_hold_minutes": LIVE_MIN_HOLD_MINUTES,
           "no_buy_last_minutes": LIVE_NO_BUY_LAST_MINUTES, "no_buy_after": _cutoff_label(LIVE_NO_BUY_AFTER_MIN),
           "fractional": LIVE_FRACTIONAL, "frac_chunk": LIVE_FRAC_CHUNK,
           "approval": {"on": LIVE_APPROVAL, "over_dollars": LIVE_APPROVAL_MIN, "minutes": LIVE_APPROVAL_MINUTES, "email_key_set": bool(os.environ.get("RESEND_API_KEY", "").strip())},
           "last_cycle": live_engine["last_cycle"], "last_error": live_engine["last_error"]}
    if _live_ready():
        try:
            out["account"] = _cust_overview(None, conn=live_conn())
        except Exception:
            out["account"] = None
        try:
            uid = _live_state_uid()
            st = _cust_state_load(uid) if uid else {}
            out["feed"] = (st.get("feed") or [])[:20]
            out["sim"] = _sim_summary(st) if LIVE_DRY_RUN else None
            br = st.get("breaker") or {}
            out["breaker"] = {"max_drawdown_pct": LIVE_MAX_DRAWDOWN_PCT, "peak": br.get("peak"), "tripped": bool(br.get("tripped")),
                              "tripped_at": br.get("tripped_at"), "equity_at_trip": br.get("equity_at_trip"),
                              "reset_pending": live_engine.get("breaker_reset", False)}
        except Exception:
            out["feed"] = []
        try:
            a = requests.get(f"{LIVE_BASE}/account", headers=live_conn()["hdrs"], timeout=10).json()
            mult = float(a.get("multiplier", 1) or 1)
            out["account_type"] = {"kind": "cash" if mult <= 1 else "margin", "multiplier": mult,
                                   "daytrade_count": a.get("daytrade_count"), "pdt": bool(a.get("pattern_day_trader"))}
        except Exception:
            out["account_type"] = None
    return jsonify(out)

@app.route("/api/live/pause", methods=["POST"])
@require_api_key
def live_pause():
    live_engine["paused"] = True
    return jsonify({"ok": True, "paused": True})

@app.route("/api/live/resume", methods=["POST"])
@require_api_key
def live_resume():
    live_engine["paused"] = False
    live_engine["last_error"] = ""
    return jsonify({"ok": True, "paused": False})

@app.route("/api/live/breaker/reset", methods=["POST"])
@require_api_key
def live_breaker_reset():
    """Owner presses 'Resume buying' after a breaker trip (or after adding/withdrawing money, which moves the
    high-water mark). The next cycle clears the trip and starts a fresh high from the current account value."""
    live_engine["breaker_reset"] = True
    return jsonify({"ok": True})

# ---- Background threads: engine, Congress engine, weekly email ----
# ===========================================================================
# Seed sim: pretend $300 accounts (no orders, no real money, no Alpaca account involved).
# Purpose: find out whether a very small account can grow instead of hovering ("dangling").
# Two styles run side by side on the SAME signals as the live and paper engines:
#   calm    = many small positions, 4% stop (the baseline)
#   focused = one or two bigger positions, 2% stop, bigger profit targets
# Fractional shares are allowed (that is how a real Seed user would buy). All limits are
# percentages of the starting amount, so they scale if SEEDSIM_START changes.
# Turn off with SEEDSIM=0 in Render; change the start amount with SEEDSIM_START (default 300).
# ===========================================================================
import copy as _copy
SEEDSIM_ENABLED = os.environ.get("SEEDSIM", "1").strip() != "0"
SEEDSIM_START = _live_num("SEEDSIM_START", 300)
SEEDSIM_MIN_HOLD_MINUTES = _live_num("SEEDSIM_MIN_HOLD_MINUTES", 4320)   # no AI sell for 3 days after a buy (stop-loss still works any time); set the env var to change it
SEEDSIM_COOLDOWN_MINUTES = 30       # same spacing as the other engines
SEEDSIM_NO_BUY_LAST_MINUTES = 60    # same near-close cutoff as live
SEEDSIM_DANGLE_DAYS = 30            # judged after this many trading days
SEEDSIM_DANGLE_BAND_PCT = 2.0       # "dangling" = never left +/-2% of the start in that time
SEEDSIM_CONFIGS = {
    "calm": {"label": "Calm", "max_invested": 0.50, "max_position": 0.17, "chunk": 0.083, "max_positions": 6,
             "stop_pct": 4.0, "tiers": [(5.0, 0.34), (10.0, 0.33)], "final_pct": 15.0, "daily_loss": 0.02},
    "focused": {"label": "Focused", "max_invested": 0.90, "max_position": 0.50, "chunk": 0.25, "max_positions": 2,
                "stop_pct": 2.0, "tiers": [(6.0, 0.50)], "final_pct": 12.0, "daily_loss": 0.033},
}

def _seed_new_sim(key, today):
    st = float(SEEDSIM_START)
    return {"key": key, "start": st, "cash": st, "pos": {}, "realized": 0.0, "wins": 0, "losses": 0,
            "gross_win": 0.0, "gross_loss": 0.0, "trades": 0, "started": today, "day": None, "day_start": None,
            "history": [], "cooldowns": {}, "feed": [], "peak": st, "max_dd_pct": 0.0, "last_eq": st,
            "limit_logged": False}

def _seed_log(sim, est, msg):
    sim["feed"].insert(0, f"{est.strftime('%m-%d %I:%M %p')} · {msg}")
    sim["feed"] = sim["feed"][:25]

def _seed_cool_left(sim, sym, side, mins, now_ts):
    t = (sim["cooldowns"].get(sym) or {}).get(side)
    if not t:
        return 0.0
    left = mins - (now_ts - t) / 60.0
    return left if left > 0 else 0.0

def _seed_equity(sim):
    return round(sim["cash"] + sum(p["qty"] * p.get("last", p["avg"]) for p in sim["pos"].values()), 2)

def _seed_sell(sim, sym, qty, price, est, now_ts, why):
    p = sim["pos"].get(sym)
    if not p or qty <= 0 or price <= 0:
        return
    qty = min(qty, p["qty"])
    pl = (price - p["avg"]) * qty
    sim["cash"] = round(sim["cash"] + qty * price, 4)
    sim["realized"] = round(sim["realized"] + pl, 4)
    sim["trades"] += 1
    if pl >= 0:
        sim["wins"] += 1; sim["gross_win"] += pl
    else:
        sim["losses"] += 1; sim["gross_loss"] += -pl
    p["qty"] = round(p["qty"] - qty, 6)
    sim["cooldowns"].setdefault(sym, {})["sell"] = now_ts
    _seed_log(sim, est, f"🔴 Sold {qty:.4f} {sym} at about ${price:.2f} ({why}). {'+' if pl >= 0 else '-'}${abs(pl):.2f}")
    if p["qty"] * price < 0.5:        # leftover dust: close it
        sim["cash"] = round(sim["cash"] + p["qty"] * price, 4)
        sim["pos"].pop(sym, None)

def _seed_buy(sim, sym, dollars, price, est, now_ts, agreeing, total):
    qty = round(dollars / price, 6)
    if qty <= 0:
        return
    p = sim["pos"].get(sym) or {"qty": 0.0, "avg": 0.0, "last": price, "bought_at": now_ts, "origin": 0.0, "tiers": []}
    tot = p["qty"] + qty
    p["avg"] = round((p["qty"] * p["avg"] + qty * price) / tot, 6)
    p["qty"], p["last"], p["bought_at"] = round(tot, 6), price, now_ts
    if p["qty"] > p.get("origin", 0.0):
        p["origin"], p["tiers"] = p["qty"], []
    sim["pos"][sym] = p
    sim["cash"] = round(sim["cash"] - qty * price, 4)
    sim["cooldowns"].setdefault(sym, {})["buy"] = now_ts
    _seed_log(sim, est, f"🟢 Bought ${dollars:.2f} of {sym} ({qty:.4f} shares at about ${price:.2f}). {agreeing} of {total} signals agreed.")

def seedsim_run_cycle(sim, cfg, signals, regime, est, mtc, cutoff_passed, now_ts=None):
    """One pass for one pretend account. Mutates and returns sim."""
    now_ts = now_ts if now_ts is not None else time.time()
    today = est.strftime("%Y-%m-%d")
    st = sim["start"]
    for sym, p in sim["pos"].items():                      # mark to market
        px = float((signals.get(sym) or {}).get("price") or 0)
        if px > 0:
            p["last"] = px
    eq = _seed_equity(sim)
    if sim["day"] != today:                                # new trading day
        if sim["day"]:
            sim["history"].append({"d": sim["day"], "eq": round(sim["last_eq"], 2)})
            sim["history"] = sim["history"][-400:]
        sim["day"], sim["day_start"], sim["limit_logged"] = today, eq, False
    r = RISK_PROFILES["balanced"]["rules"]

    # 1) sells first: stop-loss, profit targets, then AI sell signals (after the minimum hold)
    for sym in list(sim["pos"].keys()):
        p = sim["pos"][sym]
        price = p.get("last") or 0
        if price <= 0 or p["qty"] <= 0:
            continue
        pct = (price - p["avg"]) / p["avg"] * 100
        if pct <= -cfg["stop_pct"]:
            _seed_sell(sim, sym, p["qty"], price, est, now_ts, f"stop-loss, fell {abs(pct):.1f}%")
            continue
        if len(p["tiers"]) != len(cfg["tiers"]):
            p["tiers"] = [False] * len(cfg["tiers"])
        done = False
        for i, (tp, fr) in enumerate(cfg["tiers"]):
            if p["tiers"][i] or pct < tp:
                continue
            p["tiers"][i] = True
            _seed_sell(sim, sym, min(p["qty"], p["origin"] * fr), price, est, now_ts, f"profit target +{pct:.1f}%")
            done = True
            break
        if done:
            continue
        if pct >= cfg["final_pct"]:
            _seed_sell(sim, sym, p["qty"], price, est, now_ts, f"final profit target +{pct:.1f}%")
            continue
        sig = signals.get(sym)
        if sig and (sig.get("ai") or {}).get("side") == "sell":
            held_min = (now_ts - p.get("bought_at", now_ts)) / 60.0
            if held_min >= SEEDSIM_MIN_HOLD_MINUTES and _seed_cool_left(sim, sym, "sell", SEEDSIM_COOLDOWN_MINUTES, now_ts) <= 0 \
                    and _seed_cool_left(sim, sym, "buy", SEEDSIM_COOLDOWN_MINUTES, now_ts) <= 0:
                _seed_sell(sim, sym, p["qty"], price, est, now_ts, "AI sell signal")

    # 2) at most one new buy per cycle
    eq = _seed_equity(sim)
    day_pl = eq - (sim["day_start"] or eq)
    limit_hit = day_pl <= -cfg["daily_loss"] * st
    if limit_hit and not sim["limit_logged"]:
        sim["limit_logged"] = True
        _seed_log(sim, est, f"🔴 Daily loss limit reached (${day_pl:.2f}). No new buys today.")
    blocked = limit_hit or cutoff_passed or mtc < SEEDSIM_NO_BUY_LAST_MINUTES
    required, out_of = _cust_conf_required(regime or {}, 0)
    if not blocked and required is not None:
        for sym in MARKET_SCAN_LIST:
            sig = signals.get(sym)
            if not sig:
                continue
            ai, price = sig["ai"], float(sig["price"] or 0)
            if price <= 0 or ai.get("side", "buy") != "buy":
                continue
            if ai.get("confidence", 0) < r["minConfidence"] or ai.get("volatility", 100) > r["maxVolatility"] or ai.get("sync", 0) < r["minSyncScore"]:
                continue
            sigs = list(sig["base"]) + [("ai", True)]
            agreeing, total = sum(1 for _, ok in sigs if ok), len(sigs)
            if agreeing < min(required, total):
                continue
            if _seed_cool_left(sim, sym, "buy", SEEDSIM_COOLDOWN_MINUTES, now_ts) > 0 or _seed_cool_left(sim, sym, "sell", SEEDSIM_COOLDOWN_MINUTES, now_ts) > 0:
                continue
            if sym not in sim["pos"] and len(sim["pos"]) >= cfg["max_positions"]:
                continue
            cur_val = sim["pos"][sym]["qty"] * price if sym in sim["pos"] else 0.0
            invested = sum(q["qty"] * q.get("last", q["avg"]) for q in sim["pos"].values())
            dollars = min(cfg["chunk"] * st, cfg["max_position"] * st - cur_val, cfg["max_invested"] * st - invested, sim["cash"])
            if dollars < 1.0:
                continue
            _seed_buy(sim, sym, dollars, price, est, now_ts, agreeing, total)
            break

    eq = _seed_equity(sim)
    sim["last_eq"] = eq
    sim["peak"] = max(sim["peak"], eq)
    if sim["peak"] > 0:
        sim["max_dd_pct"] = round(max(sim["max_dd_pct"], (sim["peak"] - eq) / sim["peak"] * 100), 2)
    return sim

def seedsim_summary(sim, cfg):
    eq = _seed_equity(sim)
    st = sim["start"]
    days = len(sim["history"]) + (1 if sim.get("day") else 0)
    closes = [h["eq"] for h in sim["history"]] + [eq]
    band = SEEDSIM_DANGLE_BAND_PCT / 100.0
    stayed_in_band = all(st * (1 - band) <= c <= st * (1 + band) for c in closes)
    if days < SEEDSIM_DANGLE_DAYS:
        verdict = f"early ({days} of {SEEDSIM_DANGLE_DAYS} trading days)"
    elif stayed_in_band:
        verdict = "dangling (stayed within 2% of the start)"
    else:
        verdict = "moving (left the 2% band)"
    n = sim["wins"] + sim["losses"]
    return {"key": sim["key"], "label": cfg["label"], "start": st, "equity": eq, "return_pct": round((eq - st) / st * 100, 2),
            "cash": round(sim["cash"], 2), "realized": round(sim["realized"], 2), "trades": sim["trades"],
            "win_rate_pct": round(sim["wins"] / n * 100, 1) if n else None,
            "profit_factor": round(sim["gross_win"] / sim["gross_loss"], 2) if sim["gross_loss"] > 0 else None,
            "max_dd_pct": sim["max_dd_pct"], "days": days, "verdict": verdict,
            "positions": [{"symbol": k, "qty": round(v["qty"], 4), "avg": round(v["avg"], 2), "last": round(v.get("last", v["avg"]), 2)} for k, v in sim["pos"].items()],
            "feed": sim["feed"][:8]}

def seedsim_cycle():
    if not SEEDSIM_ENABLED or not is_market_hours():
        return
    if not _cust_shared["signals"] or time.time() - _cust_shared["ts"] > 600:
        _cust_refresh_shared()
    signals, regime = _cust_shared["signals"], _cust_shared["regime"] or {}
    if not signals:
        return
    est = datetime.now(pytz.timezone("America/New_York"))
    mtc = _minutes_to_close(est)
    cutoff = PAPER_NO_BUY_AFTER_MIN is not None and _paper_buy_cutoff_passed(est=est, cutoff=PAPER_NO_BUY_AFTER_MIN)
    today = est.strftime("%Y-%m-%d")
    for key, cfg in SEEDSIM_CONFIGS.items():
        sim = _copy.deepcopy(seedsim_state["sims"].get(key) or _seed_new_sim(key, today))
        seedsim_run_cycle(sim, cfg, signals, regime, est, mtc, cutoff)
        seedsim_state["sims"][key] = sim          # swap in the finished copy in one step
    save_state()
    try:
        ab_cycle()
    except Exception as e:
        logger.error(f"A/B sim error: {type(e).__name__}: {str(e)[:120]}")

# ---------------------------------------------------------------------------
# /health: for an OUTSIDE monitor (e.g. UptimeRobot). No key needed, reveals nothing sensitive.
# 200 = fine. 503 = a problem. Outside market hours it is fine as long as the server answers.
# During market hours the paper engine must have FINISHED a scan within HEALTH_MAX_SCAN_MIN minutes
# (counted from the open for the first 10 minutes of the day).
# ---------------------------------------------------------------------------
HEALTH_MAX_SCAN_MIN = _trail_num("HEALTH_MAX_SCAN_MIN", 10)

@app.route("/health")
def health_route():
    now = time.time()
    out = {"server": "up", "checked_at": datetime.utcnow().isoformat() + "Z"}
    try:
        open_now = bool(is_market_hours())
    except Exception:
        open_now = False
    out["market_open"] = open_now
    if not engine_state.get("running"):
        out.update(status="ok", message="Server is up. The Auto Engine was stopped by you, so it is not scanning or buying.")
        return jsonify(out), 200
    if not open_now:
        out.update(status="ok", message="Server is up. Market closed, so no scans are expected.")
        return jsonify(out), 200
    est = datetime.now(pytz.timezone("America/New_York"))
    open_ts = now - ((est.hour * 60 + est.minute) - (9 * 60 + 30)) * 60 - est.second
    last = float(engine_state.get("last_scan_done") or 0)
    age_min = (now - max(last, open_ts)) / 60.0
    out["minutes_since_last_finished_scan"] = round(age_min, 1)
    try:
        out["live_engine"] = {"paused_new_buys": bool(live_engine.get("paused")), "last_error": live_engine.get("last_error") or ""}
    except Exception:
        pass
    if age_min > HEALTH_MAX_SCAN_MIN:
        out.update(status="problem", message=(f"The Auto Engine has not finished a scan in {age_min:.0f} minutes (limit {HEALTH_MAX_SCAN_MIN:g}). "
                   "No new buys are happening, and stops and profit-taking are not being checked by the app until it recovers. "
                   "Open Render > Logs to see why, or redeploy."))
        return jsonify(out), 503
    out.update(status="ok", message="Server is up and the Auto Engine finished a scan recently.")
    return jsonify(out), 200

# ---------------------------------------------------------------------------
# AI vs NO-AI experiment (forward test, pretend accounts, no orders). Same start amount, same sizing,
# stops and profit targets, same stocks, same signals. The only difference: in the "price rules only" account the
# AI's opinion is neutralised (it always agrees, never says sell), so entries come from the price-based signals alone.
# ---------------------------------------------------------------------------
AB_ENABLED = os.environ.get("AB_SIM", "1").strip() != "0"
AB_START = _live_num("AB_START", 10000)
AB_CFG = {"label": "A/B", "max_invested": 0.50, "max_position": 0.17, "chunk": 0.083, "max_positions": 6,
          "stop_pct": 4.0, "tiers": [(5.0, 0.34), (10.0, 0.33)], "final_pct": 15.0, "daily_loss": 0.02}
AB_NEUTRAL_AI = {"side": "buy", "confidence": 100, "volatility": 0, "sync": 100}
AB_LABELS = {"ai": "With AI (price rules + AI judgment)", "base": "Price rules only (no AI)",
             "ha": "Price rules + Heikin-Ashi exit (no AI): sells after 1 red daily Heikin-Ashi candle"}
AB_HA_ENABLED = os.environ.get("AB_HA", "1").strip() != "0"
_ab_bars_cache = {}      # symbol -> (date it was fetched, completed daily bars)

def _ab_daily_bars(sym, today):
    """Completed daily bars (today's unfinished bar excluded), cached once per day. None if the download fails."""
    c = _ab_bars_cache.get(sym)
    if c and c[0] == today:
        return c[1]
    try:
        start = (datetime.utcnow() - timedelta(days=140)).strftime("%Y-%m-%dT00:00:00Z")
        r = requests.get(f"{ALPACA_DATA_URL}/stocks/{sym}/bars", headers=alpaca_hdrs(), timeout=15,
                         params={"timeframe": "1Day", "start": start, "limit": 200, "feed": "iex", "adjustment": "split"})
        if not r.ok:
            return None
        bars = [{"d": b["t"][:10], "o": b["o"], "h": b["h"], "l": b["l"], "c": b["c"], "v": b["v"]}
                for b in r.json().get("bars", []) if b["t"][:10] < today]
        if len(bars) < 5:
            return None
        _ab_bars_cache[sym] = (today, bars)
        return bars
    except Exception as e:
        logger.warning(f"A/B Heikin-Ashi bars {sym}: {e}")
        return None

def _ab_ha_exits(sim, est, now_ts):
    """Sell a holding when the last COMPLETED daily Heikin-Ashi candle is red. Same timing as the backtest: the signal comes from
    a finished day and the order goes out the next trading day. Only positions bought on an earlier day are checked.
    If the price history can't be downloaded the position is simply kept (the stop and profit targets still work)."""
    today = est.strftime("%Y-%m-%d")
    et = pytz.timezone("America/New_York")
    for sym in list(sim["pos"].keys()):
        p = sim["pos"][sym]
        price = p.get("last") or 0
        if price <= 0 or p["qty"] <= 0:
            continue
        if datetime.fromtimestamp(p.get("bought_at", now_ts), et).strftime("%Y-%m-%d") >= today:
            continue
        bars = _ab_daily_bars(sym, today)
        if not bars:
            continue
        if _bt_ha_red(bars, len(bars) - 1, 1):
            _seed_sell(sim, sym, p["qty"], price, est, now_ts, "Heikin-Ashi candle turned red")

def _ab_new(key, today):
    sim = _seed_new_sim(key, today)
    for k in ("start", "cash", "peak", "last_eq"):
        sim[k] = float(AB_START)
    return sim

def ab_cycle():
    if not AB_ENABLED or not is_market_hours():
        return
    signals, regime = _cust_shared["signals"], _cust_shared["regime"] or {}
    if not signals or time.time() - _cust_shared["ts"] > 600:
        return
    est = datetime.now(pytz.timezone("America/New_York"))
    mtc = _minutes_to_close(est)
    cutoff = PAPER_NO_BUY_AFTER_MIN is not None and _paper_buy_cutoff_passed(est=est, cutoff=PAPER_NO_BUY_AFTER_MIN)
    today = est.strftime("%Y-%m-%d")
    ab = seedsim_state.setdefault("ab", {})
    neutral = {sym: dict(sg, ai=dict(AB_NEUTRAL_AI)) for sym, sg in signals.items()}
    keys = [("ai", signals), ("base", neutral)] + ([("ha", neutral)] if AB_HA_ENABLED else [])
    for key, sg in keys:
        if key == "ha" and not ab.get("ha") and ab.get("base"):
            sim = _copy.deepcopy(ab["base"])      # starts as an exact copy of the no-AI account so the comparison has one difference
            sim["key"] = "ha"
        else:
            sim = _copy.deepcopy(ab.get(key) or _ab_new(key, today))
        seedsim_run_cycle(sim, AB_CFG, sg, regime, est, mtc, cutoff)
        if key == "ha":
            _ab_ha_exits(sim, est, time.time())
        ab[key] = sim
    ab["ai_calls"] = int(engine_state.get("ai_calls", 0))
    ab.setdefault("started", today)
    save_state()

@app.route("/api/ab/status")
@require_api_key
def ab_status():
    ab = seedsim_state.get("ab") or {}
    out = {"enabled": AB_ENABLED, "start": AB_START, "started": ab.get("started"),
           "question": "Does adding AI judgment improve results compared with the same price-based rules without it? And does selling after a red Heikin-Ashi candle (third account) smooth the ride compared with the no-AI account?",
           "note": "Both are pretend accounts run by the app's own simulator, not Alpaca orders, so treat this as a comparison of rules, not of real fills. The first several weeks are observation, not a pass/fail test.",
           "ai_calls": int(engine_state.get("ai_calls", 0)), "sims": []}
    for key in ("ai", "base", "ha"):
        sim = ab.get(key)
        if sim:
            sm = seedsim_summary(sim, dict(AB_CFG, label=AB_LABELS[key]))
            inv = sum(q["qty"] * q.get("last", q["avg"]) for q in sim["pos"].values())
            sm["invested_pct"] = round(inv / sm["equity"] * 100, 1) if sm["equity"] else 0
            out["sims"].append(sm)
    return jsonify(out)

def seedsim_loop():
    time.sleep(90)       # start a little after the live engine so they share one AI scan
    while True:
        try:
            seedsim_cycle()
        except Exception as e:
            logger.error(f"seed sim error: {type(e).__name__}: {str(e)[:120]}")
        time.sleep(300)

@app.route("/api/seedsim/status")
@require_api_key
def seedsim_status():
    out = {"enabled": SEEDSIM_ENABLED, "start": SEEDSIM_START, "dangle_days": SEEDSIM_DANGLE_DAYS, "sims": []}
    for key, cfg in SEEDSIM_CONFIGS.items():
        sim = seedsim_state["sims"].get(key)
        if sim:
            out["sims"].append(seedsim_summary(sim, cfg))
    return jsonify(out)

@app.route("/api/seedsim/reset", methods=["POST"])
@require_api_key
def seedsim_reset():
    """Start both pretend accounts over from the current SEEDSIM_START amount."""
    seedsim_state["sims"] = {}
    save_state()
    return jsonify({"ok": True})

# Started from inside the process that SERVES requests, never at import time.
# gunicorn can import this file in its master process and then fork the worker.
# Threads don't survive a fork, so threads started at import lived in the master
# while the dashboard talked to a worker copy that had none: Stop/Start and
# settings changes never reached the real engine, and any lock held at the
# moment of the fork stayed locked forever in the worker (that is also what
# caused the old netrc "SystemExit" blips). Now each process starts its own
# threads on its first request — Render's health check hits "/" seconds after
# boot — and only once per process.
_threads_pid = None
_threads_lock = threading.Lock()

def ensure_background_threads():
    global _threads_pid
    pid = os.getpid()
    if _threads_pid == pid:
        return
    with _threads_lock:
        if _threads_pid == pid:
            return
        _threads_pid = pid
        engine_state['running'] = True
        threading.Thread(target=engine_loop, daemon=True).start()
        log_scan("🚀 Auto engine started on server boot")
        if os.environ.get("CONGRESS_COPY", "1").strip().lower() in ("0", "off", "false", "no"):
            congress_state['running'] = False
            log_congress("🏛️ Congressional copy engine is OFF (CONGRESS_COPY=0)")
        else:
            congress_state['running'] = True
            threading.Thread(target=congress_loop, daemon=True).start()
            log_congress("🏛️ Congressional copy engine started on server boot")
        # Runs independently of engine on/off state — always checking for Saturday.
        threading.Thread(target=weekly_email_loop, daemon=True).start()
        # Customer engine: only exists when CUSTOMER_ENGINE=1. Otherwise nothing runs.
        if CUSTOMER_ENGINE_ENABLED:
            threading.Thread(target=customer_engine_loop, daemon=True).start()
        # Owner's live-money engine: only with LIVE_ENGINE=1 and live keys; starts in practice mode.
        if _live_ready():
            threading.Thread(target=live_engine_loop, daemon=True).start()
        # Seed sim: pretend $300 accounts, no orders and no keys needed.
        if SEEDSIM_ENABLED:
            threading.Thread(target=seedsim_loop, daemon=True).start()

@app.before_request
def _boot_background_threads():
    ensure_background_threads()

if __name__ == "__main__":
    app.run(host="0.0.0.0", port=int(os.environ.get("PORT", 5000)))
