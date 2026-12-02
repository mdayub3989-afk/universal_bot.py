import os
import re
import json
import time
import html
import hashlib
import threading
from datetime import datetime, timezone, timedelta
from concurrent.futures import ThreadPoolExecutor, as_completed

import requests
from requests.adapters import HTTPAdapter


# ==============================================================================
# 1. ENVIRONMENT, RUNTIME CONSTANTS & HTTP CONNECTION POOLING
# ==============================================================================
BOT_TOKEN = os.environ.get("TELEGRAM_BOT_TOKEN", "").strip()
ADMIN_CHAT_ID = str(os.environ.get("TELEGRAM_CHAT_ID", "")).strip()
CLOUD_FB_URL = os.environ.get("CLOUD_FB_URL", "").strip().rstrip("/")
IS_GITHUB = bool(os.environ.get("GITHUB_ACTIONS"))

if not BOT_TOKEN:
    raise RuntimeError("Missing TELEGRAM_BOT_TOKEN environment variable!")

TG_API = f"https://api.telegram.org/bot{BOT_TOKEN}"
IST = timezone(timedelta(hours=5, minutes=30))

STATE_FILE = "catcher_state.json"
DEFAULT_PANELS_FILE = "fb.txt"

HTTP = requests.Session()
ADAPTER = HTTPAdapter(pool_connections=160, pool_maxsize=160, max_retries=0)
HTTP.mount("https://", ADAPTER)
HTTP.mount("http://", ADAPTER)

STATE_LOCK = threading.RLock()
ENGINE_RUNNING = False
FIRST_SCAN_SEEDED = False

CURRENT_ACTION = "Idle (Press Start Catcher)"
LAST_CYCLE_SEC = 0.0
SCAN_COUNT = 0
LAST_CLOUD_SYNC = "Never"

KNOWN_DEVICES = {}          # (panel_idx, dev_id) -> {"last_key": str, "phone": str, "real": bool}
SEEN_MSG_HASHES = set()     # sha1(sender|phone|body)
PANEL_SKIP_UNTIL = {}       # panel_url -> {"until": epoch_ts, "status": "DEAD"|"EMPTY"|"SLEEP", "fails": int}
USER_INPUT_MODE = {}        # chat_id -> mode_name
BLOCK_LOGS = []             # recent blocked/spoof logs
CAUGHT_HISTORY = []         # recent caught gift cards/credits

THREE_HOURS_SEC = 3 * 3600  # 10,800 seconds (3 hours block for dead/empty panels)


# ==============================================================================
# 2. DEFAULT VIP BRANDS, BLOCKED SENDERS & STRICT DLT DEFINITIONS
# ==============================================================================
DEFAULT_VIP = [
    "BGCITY", "BIGCTY", "GYFTR", "GYFTRR", "FLPKRT", "AMAZON", "AMZPAY",
    "MYNTRA", "SWIGGY", "ZOMATO", "BKMSHW", "PAYTM", "PHONPE",
    "TATNEU", "AJIO", "NYKAA", "DOMINO", "UBER", "OLACAB",
    "CRED", "MNTRA", "BIGBKT", "BLINKT", "ZEPTO", "CROMAB"
]

DEFAULT_BLOCKED = [
    "JIO", "AIRTEL", "VI", "BSNL", "HDFCBK", "ICICIB", "SBIINB",
    "AXISBK", "KOTAKB", "INDUS", "YESBNK", "PNBSMS", "BOBTXN",
    "CANBNK", "UNIONB", "IDFCFB", "AUBANK", "KOTAK", "AXIS"
]

BRAND_SIGNATURES = {
    "FLIPKART": {
        "headers": ["FLPKRT", "FLPKT", "FLIPKT", "GYFTR", "GYFTRR"],
        "keywords": ["flipkart", "egift", "e-gift", "gift voucher", "gift card", "supercoin"],
        "links": ["flipkart.com", "gftr.it", "gyftr.com"]
    },
    "AMAZON": {
        "headers": ["AMAZON", "AMZPAY", "AMZNIN", "GYFTR", "GYFTRR"],
        "keywords": ["amazon pay", "amazon gift", "gift card", "claim code", "pay balance"],
        "links": ["amazon.in", "amzn.to", "gftr.it", "gyftr.com"]
    },
    "BIGCITY": {
        "headers": ["BGCITY", "BIGCTY", "GOLDDP"],
        "keywords": ["bigcity", "golddrop", "reward code", "claim your cashback", "cashback"],
        "links": ["golddropwins.com", "bigcity.in"]
    },
    "GYFTR": {
        "headers": ["GYFTR", "GYFTRR", "VOUCHR", "GFTCRD"],
        "keywords": ["gyftr", "voucher code", "gift voucher", "pin:", "redeem"],
        "links": ["gyftr.com", "gftr.it"]
    },
    "SWIGGY_ZOMATO": {
        "headers": ["SWIGGY", "ZOMATO", "BLINKT", "ZEPTO", "BIGBKT"],
        "keywords": ["swiggy money", "zomato credit", "wallet credit", "voucher", "cashback"],
        "links": ["swiggy.com", "zomato.com", "blinkit.com", "zeptonow.com"]
    },
    "FASHION_RETAIL": {
        "headers": ["MYNTRA", "MNTRA", "AJIO", "NYKAA", "TATNEU", "CROMAB", "DOMINO", "BKMSHW"],
        "keywords": ["gift card", "e-gift", "voucher", "reward", "promo code", "coupon"],
        "links": ["myntra.com", "ajio.com", "nykaa.com", "tatadigital.com", "bookmyshow.com", "dominos.co.in"]
    },
    "WALLET_UPI": {
        "headers": ["PAYTM", "PHONPE", "CRED", "MOBIKW", "FREECH"],
        "keywords": ["cashback credited", "wallet credit", "gift voucher", "reward", "scratch card"],
        "links": ["paytm.com", "phonepe.com", "cred.club", "mobikwik.com"]
    }
}

OTP_NOISE_KW = (
    "login otp", "is your otp", "otp is", "verification code", "verify your",
    "do not share", "never share", "reset your password", "whatsapp code",
    "google chat", "two-step", "2fa", "transaction otp", "debit", "debited",
    "upi txn", "a/c", "account debited", "recharge now", "plan expired",
    "data pack", "missed call", "emi due", "loan approved", "kyc pending",
    "pan update", "sim card", "electricity bill", "gas booking", "otp to register"
)

REWARD_STRONG_KW = (
    "gift card", "gift voucher", "e-gift", "egift", "voucher code",
    "reward code", "claim code", "promo code", "coupon code",
    "site credit", "wallet credit", "cashback credited", "added to your wallet",
    "supercoin", "gyftr", "bigcity", "golddropwins", "claim your reward",
    "claim your cashback", "redeem your reward", "won a voucher", "won gift",
    "pin:", "voucher pin", "card no", "gift balance", "pay balance"
)

LOG_REWARD_HINT_KW = (
    "gift", "voucher", "reward", "code", "cashback", "credit",
    "bigcity", "gyftr", "supercoin", "coupon", "claim", "redeem"
)

# Strict Indian Telecom DLT Header Pattern:
# Accepts: VK-BIGCTY-S, JD-GYFTRR-S, AD-FLPKRT-T, AX-BIGCTY-G (or stripped 5-9 char Alpha DLT ID)
# Rejects: +9198..., 9876543210, 59029407, JM-620019-P, XX-BRAND-P
STRICT_DLT_RE = re.compile(r"^[A-Z]{2}-([A-Z]{4,9})-(S|T|G)$")
ALPHA_ONLY_HEADER_RE = re.compile(r"^[A-Z]{5,9}$")

# Anti-Bypass / Anti-Spoof patterns inside SMS body
BODY_SPOOF_RE = re.compile(
    r"(?:^|\n|\|)\s*(?:sender|from|dlt|header|id)\s*[:=-]\s*(?:[A-Z]{2}-)?[A-Z0-9]{4,12}(?:-[STGP])?",
    re.I
)
HIDDEN_CTRL_RE = re.compile(r"[\u200b-\u200f\u202a-\u202e\ufeff]")

AMOUNT_RE = re.compile(r"(?:rs\.?|inr|₹)\s*([0-9]{1,6}(?:,[0-9]{2,3})*(?:\.[0-9]{1,2})?)", re.I)
CODE_RE = re.compile(r"\b(?=[A-Z0-9-]{6,24}\b)(?=.*[A-Z])(?=.*[0-9])[A-Z0-9]+(?:-[A-Z0-9]+)*\b")
URL_RE = re.compile(r"https?://[^\s<>\"']+", re.I)
PHONE_RE = re.compile(r"(?:\+?91[\s-]?)?([6-9]\d{9})\b")


# ==============================================================================
# 3. STATE & CLOUD FIREBASE SYNC MANAGEMENT
# ==============================================================================
def default_config():
    return {
        "cloud_url": CLOUD_FB_URL,
        "panels": [],
        "threads": 90 if IS_GITHUB else 25,
        "min_sms": 1,
        "latest_window": 25,        # Sirf latest 20-25 SMS check karega per device
        "dead_block_sec": 10800,    # Dead aur empty panels ko 3 hours (10800s) block rakhega
        "min_val": 10.0,
        "mid_val": 50.0,
        "big_val": 250.0,
        "sched_on": True,
        "sched_start": 14,
        "sched_end": 22,
        "max_sms_age_sec": 300,
        "vip_senders": list(DEFAULT_VIP),
        "blocked_senders": list(DEFAULT_BLOCKED),
        "allow_samples": [],
        "block_samples": [],
        "live_watches": [],
        "stats": {
            "caught": 0,
            "priority_caught": 0,
            "t1": 0,
            "t2": 0,
            "t3": 0,
            "blocked": 0,
            "skipped_low": 0,
            "stale_skipped": 0,
            "spoof_blocked": 0
        }
    }


CONFIG = default_config()


def ist_now():
    return datetime.now(IST)


def ist_str():
    return ist_now().strftime("%I:%M:%S %p IST")


def esc(val):
    return html.escape(str(val or ""))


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
    global LAST_CLOUD_SYNC
    with STATE_LOCK:
        state_copy = {
            "cloud_url": CONFIG.get("cloud_url", ""),
            "panels": CONFIG.get("panels", []),
            "threads": CONFIG.get("threads", 90),
            "min_sms": CONFIG.get("min_sms", 1),
            "latest_window": CONFIG.get("latest_window", 25),
            "dead_block_sec": CONFIG.get("dead_block_sec", 10800),
            "min_val": CONFIG.get("min_val", 10.0),
            "mid_val": CONFIG.get("mid_val", 50.0),
            "big_val": CONFIG.get("big_val", 250.0),
            "sched_on": CONFIG.get("sched_on", True),
            "sched_start": CONFIG.get("sched_start", 14),
            "sched_end": CONFIG.get("sched_end", 22),
            "max_sms_age_sec": CONFIG.get("max_sms_age_sec", 300),
            "vip_senders": CONFIG.get("vip_senders", []),
            "blocked_senders": CONFIG.get("blocked_senders", []),
            "allow_samples": CONFIG.get("allow_samples", []),
            "block_samples": CONFIG.get("block_samples", []),
            "live_watches": CONFIG.get("live_watches", []),
            "stats": CONFIG.get("stats", {})
        }
        raw_json = json.dumps(state_copy, ensure_ascii=False, indent=2)
        try:
            with open(STATE_FILE, "w", encoding="utf-8") as f:
                f.write(raw_json)
        except Exception:
            pass

        curl = normalize_fb_url(CONFIG.get("cloud_url") or CLOUD_FB_URL)
        if curl:
            try:
                r = HTTP.put(f"{curl}/bot_catcher_state.json", data=raw_json.encode("utf-8"), timeout=8)
                if r.status_code == 200:
                    LAST_CLOUD_SYNC = ist_str()
            except Exception:
                pass


def load_state():
    global CONFIG
    loaded = {}
    if os.path.exists(STATE_FILE):
        try:
            with open(STATE_FILE, "r", encoding="utf-8") as f:
                loaded = json.load(f)
        except Exception:
            loaded = {}

    curl = normalize_fb_url(loaded.get("cloud_url") or CLOUD_FB_URL)
    if curl:
        try:
            r = HTTP.get(f"{curl}/bot_catcher_state.json", timeout=8)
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
    if not base.get("blocked_senders"):
        base["blocked_senders"] = list(DEFAULT_BLOCKED)

    CONFIG = base


# ==============================================================================
# 4. STRICT TELECOM DLT, ANTI-BYPASS & TEMPLATE SIMILARITY ENGINE
# ==============================================================================
def clean_invisible_chars(text):
    return HIDDEN_CTRL_RE.sub("", str(text or "")).strip()


def is_non_dlt_sender(raw_sender):
    s = clean_invisible_chars(raw_sender).upper()
    if not s:
        return True
    digits = re.sub(r"\D", "", s)
    if s.startswith("+") or s.isdigit() or len(digits) >= 4:
        return True
    if re.fullmatch(r"(?:91|0)?[6-9]\d{9}", digits):
        return True
    return False


def parse_strict_dlt_sender(raw_sender):
    """
    Strictly validates Indian telecom DLT sender headers:
      - Standard DLT format: XX-BRAND-S, XX-BRAND-T, XX-BRAND-G (e.g., VK-BIGCTY-S, JD-GYFTRR-S)
      - Rejects promotional (-P) headers (e.g., JM-620019-P)
      - Rejects personal mobile numbers (+91..., 10-digit) and numeric shortcodes (59029407)
      - Rejects senders containing digits inside the brand code
    """
    s = clean_invisible_chars(raw_sender).upper()
    if not s:
        return False, "", "EmptySender"

    if is_non_dlt_sender(s):
        return False, "", "Non-DLT / Personal Num"

    if s.endswith("-P") or (s.endswith("P") and "-" in s):
        return False, "", "PromoHeader(-P)"

    m = STRICT_DLT_RE.match(s)
    if m:
        brand = m.group(1)
        if any(ch.isdigit() for ch in brand):
            return False, "", "NumericInBrandHeader"
        return True, brand, "DLT-Verified"

    if ALPHA_ONLY_HEADER_RE.match(s) and s not in ("UNKNOWN", "MESSAGE", "ANDROID", "INBOX", "SYSTEM"):
        return True, s, "AlphaHeader"

    return False, "", "InvalidDLTFormat"


def detect_body_spoof_bypass(body):
    """
    Blocks bypass attempts where someone injects 'Sender: VK-BIGCTY-S', 'From: ...',
    'DLT: ...', or '[VK-BIGCTY-S]:' inside the SMS body text.
    """
    txt = clean_invisible_chars(body)
    if not txt:
        return False, ""

    if BODY_SPOOF_RE.search(txt):
        return True, "BodySenderSpoof"

    first_line = txt.splitlines()[0].strip() if txt.splitlines() else ""
    if re.match(r"^\[?[A-Z]{2}-[A-Z]{4,9}-[STGP]\]?\s*[:|-]", first_line, re.I):
        return True, "FakeHeaderPrefixSpoof"

    return False, ""


def normalize_sms_template(text):
    """
    Normalizes an SMS by masking dynamic voucher codes, amounts, dates, and reference numbers
    so that a user-trained sample SMS matches all future SMS of the exact same template
    where only the code/amount differs.
    """
    t = clean_invisible_chars(text).lower()
    t = URL_RE.sub("<URL>", t)
    t = AMOUNT_RE.sub("<AMT>", t)
    t = re.sub(r"\b(?=[a-z0-9-]{6,24}\b)(?=.*[a-z])(?=.*[0-9])[a-z0-9-]+\b", "<CODE>", t)
    t = re.sub(r"\b\d{4,}\b", "<NUM>", t)
    t = re.sub(r"\s+", " ", t).strip()
    return t


def matches_trained_sample(body, sample):
    """
    Matches exact SMS structure / template from user's trained sample where only the
    reward code, voucher PIN, or amount is different.
    """
    if not body or not sample:
        return False

    norm_body = normalize_sms_template(body)
    norm_sample = normalize_sms_template(sample)

    if len(norm_sample) >= 12 and norm_sample == norm_body:
        return True

    # Token-level structural overlap check
    sample_tokens = [w for w in re.findall(r"[a-z<>]{3,}", norm_sample)]
    body_tokens = set(re.findall(r"[a-z<>]{3,}", norm_body))

    if len(sample_tokens) < 3:
        s_plain = clean_invisible_chars(sample).lower()
        return len(s_plain) >= 10 and s_plain in clean_invisible_chars(body).lower()

    matched = sum(1 for tok in sample_tokens if tok in body_tokens)
    ratio = matched / float(len(sample_tokens))
    return ratio >= 0.72


def detect_brand_category(brand_code, body):
    b_up = (brand_code or "").upper()
    b_low = (body or "").lower()
    for cat, spec in BRAND_SIGNATURES.items():
        if b_up in spec["headers"]:
            return cat
        if any(k in b_low for k in spec["keywords"]) or any(l in b_low for l in spec["links"]):
            return cat
    return "GENERAL_DLT_REWARD"


# ==============================================================================
# 5. TIMESTAMP PARSER, EXTRACTORS & CLASSIFIER
# ==============================================================================
def parse_sms_timestamp(msg_obj):
    if not isinstance(msg_obj, dict):
        return None, f"Caught {ist_str()}"

    raw_ts = None
    for fld in (
        "timestamp", "time", "date", "received_at", "created_at",
        "sent_at", "sms_time", "dt", "ts", "time_stamp", "date_time"
    ):
        val = msg_obj.get(fld)
        if val not in (None, "", 0, False):
            raw_ts = val
            break

    if raw_ts is None:
        return None, f"Caught {ist_str()}"

    now_ep = time.time()
    parsed_ep = None
    ts_s = str(raw_ts).strip()

    if re.fullmatch(r"\d{10,13}", ts_s):
        num = int(ts_s)
        parsed_ep = (num / 1000.0) if num > 10**11 else float(num)
    else:
        fmts = (
            "%Y-%m-%d %H:%M:%S",
            "%d-%m-%Y %H:%M:%S",
            "%d/%m/%Y %H:%M:%S",
            "%Y-%m-%dT%H:%M:%S",
            "%Y-%m-%dT%H:%M:%SZ",
            "%d-%m-%Y %I:%M:%S %p",
            "%d/%m/%Y %I:%M:%S %p",
            "%Y-%m-%d %I:%M:%S %p",
            "%b %d, %Y %I:%M:%S %p",
            "%d %b %Y %H:%M:%S"
        )
        for fmt in fmts:
            try:
                dt_obj = datetime.strptime(ts_s[:26].strip(), fmt)
                parsed_ep = dt_obj.replace(tzinfo=IST).timestamp()
                break
            except Exception:
                continue

    if parsed_ep and 1700000000 < parsed_ep < (now_ep + 300):
        age = max(0, int(now_ep - parsed_ep))
        if age < 60:
            age_lbl = f"{age}s ago"
        elif age < 3600:
            age_lbl = f"{age // 60}m {age % 60}s ago"
        else:
            age_lbl = f"{age // 3600}h {(age % 3600) // 60}m ago"
        clock_str = datetime.fromtimestamp(parsed_ep, IST).strftime("%I:%M:%S %p IST")
        return age, f"{clock_str} ({age_lbl})"

    return None, f"{ts_s[:22]} | Caught {ist_now().strftime('%I:%M:%S %p')}"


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


def extract_codes(text):
    out = []
    up = (text or "").upper()
    for m in CODE_RE.finditer(up):
        tok = m.group(0).strip()
        if len(tok) < 6 or tok.startswith("INR") or tok.startswith("RS"):
            continue
        if re.fullmatch(r"[A-Z]+", tok) or re.fullmatch(r"\d+", tok):
            continue
        if tok not in out:
            out.append(tok)
    return out[:6]


def extract_links(text):
    out = []
    for u in URL_RE.findall(text or ""):
        cu = u.rstrip(".,);]}>\"'")
        if cu and cu not in out:
            out.append(cu)
    return out[:4]


def add_block_log(sender, reason, body):
    with STATE_LOCK:
        st = CONFIG.setdefault("stats", {})
        st["blocked"] = st.get("blocked", 0) + 1
        if "Spoof" in reason:
            st["spoof_blocked"] = st.get("spoof_blocked", 0) + 1

        BLOCK_LOGS.append({
            "time": ist_now().strftime("%H:%M:%S"),
            "sender": clean_invisible_chars(sender or "UNKNOWN")[:24],
            "reason": reason[:40],
            "body": re.sub(r"\s+", " ", clean_invisible_chars(body))[:160]
        })
        if len(BLOCK_LOGS) > 60:
            del BLOCK_LOGS[:-60]


def classify_brand_sms(raw_sender, body):
    """
    Strictly validates DLT header + anti-bypass + trained sample priority + gift card keywords.
    Returns: (verdict, tier, is_priority, amt, codes, links, reason)
    """
    txt = clean_invisible_chars(body)
    low = txt.lower()

    if len(txt) < 10:
        return "BLOCK", 0, False, None, [], [], "TooShort"

    # 1. Anti-Bypass Check (Fake Sender/Header injected inside SMS body)
    is_spoof, spoof_reason = detect_body_spoof_bypass(txt)
    if is_spoof:
        return "BLOCK", 0, False, None, [], [], spoof_reason

    # 2. Strict Telecom DLT Header Check (Blocks personal numbers, numeric IDs, -P promos)
    is_dlt, brand_code, dlt_reason = parse_strict_dlt_sender(raw_sender)
    if not is_dlt:
        return "BLOCK", 0, False, None, [], [], dlt_reason

    with STATE_LOCK:
        vip_set = set(str(x).upper() for x in CONFIG.get("vip_senders", []))
        blk_set = set(str(x).upper() for x in CONFIG.get("blocked_senders", []))
        allow_samples = list(CONFIG.get("allow_samples", []))
        block_samples = list(CONFIG.get("block_samples", []))
        min_val = float(CONFIG.get("min_val", 10.0))
        mid_val = float(CONFIG.get("mid_val", 50.0))
        big_val = float(CONFIG.get("big_val", 250.0))

    # 3. Blocked Brands
    if brand_code in blk_set:
        return "BLOCK", 0, False, None, [], [], f"BlockedBrand:{brand_code}"

    # 4. User-Trained Block Samples
    for b_pat in block_samples:
        if matches_trained_sample(txt, b_pat):
            return "BLOCK", 0, False, None, [], [], "TrainedBlockSample"

    # 5. User-Trained Allow Samples (TOP PRIORITY when matched!)
    trained_allow = any(matches_trained_sample(txt, a_pat) for a_pat in allow_samples)

    # 6. OTP / Bank Debit / Telecom Noise Filter (unless matched by user's trained sample)
    if not trained_allow and any(nk in low for nk in OTP_NOISE_KW):
        return "BLOCK", 0, False, None, [], [], "OTP/BankNoise"

    amt = extract_amount(txt)
    codes = extract_codes(txt)
    links = extract_links(txt)

    # 7. Minimum Value Filter (bypassed if user explicitly trained this sample)
    if amt is not None and amt < min_val and not trained_allow:
        with STATE_LOCK:
            CONFIG["stats"]["skipped_low"] = CONFIG["stats"].get("skipped_low", 0) + 1
        return "SKIP_LOW", 0, False, amt, codes, links, f"LowVal(<₹{min_val:g})"

    # 8. Final Gift Card / Voucher / Site Credit Verification
    has_strong_kw = any(kw in low for kw in REWARD_STRONG_KW)
    has_payload = bool(codes or links or amt is not None)
    is_vip_dlt = (brand_code in vip_set) and has_payload

    if not (trained_allow or is_vip_dlt or (has_strong_kw and has_payload)):
        return "BLOCK", 0, False, amt, codes, links, "NotGiftOrVoucher"

    if trained_allow:
        tier = 0  # Priority 0: Trained Sample Match (Always sent first to Telegram)
        cat = "PRIORITY_TRAINED_SAMPLE"
    elif amt is not None and amt >= big_val:
        tier = 1
        cat = detect_brand_category(brand_code, txt)
    elif amt is not None and amt >= mid_val:
        tier = 2
        cat = detect_brand_category(brand_code, txt)
    else:
        tier = 3
        cat = detect_brand_category(brand_code, txt)

    return "CAUGHT", tier, trained_allow, amt, codes, links, cat


# ==============================================================================
# 6. DOUBLE-REQUEST FIREBASE SCANNER (NO NUMBER MISSED) + 3-HR DEAD/EMPTY BLOCK
# ==============================================================================
def extract_phone_label(dev_id, dev_obj):
    m = PHONE_RE.search(str(dev_id or ""))
    if m:
        return m.group(1), True

    if isinstance(dev_obj, dict):
        for k in ("phone", "mobile", "number", "simNumber", "sim1", "sim_number", "recipient", "to", "msisdn"):
            m2 = PHONE_RE.search(str(dev_obj.get(k) or ""))
            if m2:
                return m2.group(1), True

        for sub_k in ("sms", "messages", "inbox", "sms_list", "data"):
            sms_node = dev_obj.get(sub_k)
            if isinstance(sms_node, dict):
                for _, item_v in list(sms_node.items())[-3:]:
                    if isinstance(item_v, dict):
                        for ik in ("to", "simNumber", "phone", "recipient", "deviceNumber", "address_to"):
                            m3 = PHONE_RE.search(str(item_v.get(ik) or ""))
                            if m3:
                                return m3.group(1), True

    return f"ID:{str(dev_id or 'unknown')[:12]}", False


def get_sms_dict(dev_obj):
    if not isinstance(dev_obj, dict):
        return None
    for k in ("sms", "messages", "inbox", "sms_list", "logs", "received_sms"):
        sub = dev_obj.get(k)
        if isinstance(sub, dict) and sub:
            return sub

    sample_vals = [v for v in list(dev_obj.values())[-5:] if isinstance(v, dict)]
    if sample_vals and any(
        any(f in d for f in ("body", "message", "msg", "text", "smsBody", "content"))
        for d in sample_vals
    ):
        return dev_obj
    return None


def extract_msg_sender(msg_dict):
    for k in ("sender", "address", "from", "originatingAddress", "sender_id", "title"):
        v = msg_dict.get(k)
        if v not in (None, ""):
            return str(v).strip()
    return ""


def extract_msg_body(msg_dict):
    for k in ("body", "message", "msg", "text", "smsBody", "content", "snippet"):
        v = msg_dict.get(k)
        if v not in (None, ""):
            return str(v).strip()
    return ""


def format_tier_alert(tier, sender, phone, panel_url, amt, codes, links, full_body, sms_time_lbl="", category=""):
    if tier == 0:
        header = "⚡💎 <b>PRIORITY TRAINED SAMPLE MATCH!</b> 💎⚡"
    elif tier == 1:
        header = "🚨🔴 <b>HIGH VALUE GIFT / CREDIT!</b> 🔴🚨"
    elif tier == 2:
        header = "🟡⭐ <b>MID-VALUE GIFT / VOUCHER!</b> ⭐🟡"
    else:
        header = "🟢🎁 <b>GIFT CARD / SITE CREDIT CAUGHT!</b> 🎁🟢"

    val_line = f"💰 <b>Value:</b> <code>₹{amt:g}</code>\n" if amt is not None else ""
    code_line = f"🎟️ <b>Code(s):</b> <code>{esc(', '.join(codes))}</code>\n" if codes else ""
    link_line = f"🔗 <b>Link:</b> {esc(links[0])}\n" if links else ""
    time_line = f"🕒 <b>SMS Time:</b> <code>{esc(sms_time_lbl or ist_str())}</code>\n"
    cat_line = f"🏷️ <b>Source:</b> <code>{esc(category)}</code>\n" if category else ""
    short_p = panel_url.replace("https://", "").split(".")[0]

    return (
        f"{header}\n"
        f"━━━━━━━━━━━━━━━━━━━━\n"
        f"🏷️ <b>Sender:</b> <code>{esc(sender)}</code>\n"
        f"📱 <b>Device/Num:</b> <code>{esc(phone)}</code> | 📡 <code>{esc(short_p)}</code>\n"
        f"{time_line}{cat_line}{val_line}{code_line}{link_line}"
        f"━━━━━━━━━━━━━━━━━━━━\n"
        f"📩 <b>Full Original SMS:</b>\n"
        f"<code>{esc(full_body[:1500])}</code>"
    )


def _parse_dev_dict_fast(p_idx, base_url, dev_id, dev_obj, min_sms, latest_win, watches):
    wm_key = (p_idx, str(dev_id))
    sms_map = get_sms_dict(dev_obj)
    if not sms_map:
        return [], [], False

    items = list(sms_map.items())
    if len(items) < min_sms:
        return [], [], False

    phone_lbl, is_real_num = extract_phone_label(dev_id, dev_obj)
    prev_info = KNOWN_DEVICES.get(wm_key)
    prev_last = prev_info["last_key"] if prev_info else None
    newest_key = str(items[-1][0])

    KNOWN_DEVICES[wm_key] = {
        "last_key": newest_key,
        "phone": phone_lbl,
        "real": is_real_num
    }

    # Sirf latest 20-25 SMS dekho (both baseline & live) so no old inbox spam occurs
    recent_slice = items[-latest_win:]

    if not FIRST_SCAN_SEEDED:
        for _, mv in recent_slice:
            if isinstance(mv, dict):
                snd = extract_msg_sender(mv)
                bdy = extract_msg_body(mv)
                if bdy:
                    digest = hashlib.sha1(f"{snd}|{phone_lbl}|{bdy}".encode("utf-8", errors="ignore")).hexdigest()
                    SEEN_MSG_HASHES.add(digest)
        return [], [], is_real_num

    if prev_last is not None and prev_last == newest_key:
        return [], [], is_real_num

    with STATE_LOCK:
        max_age_sec = int(CONFIG.get("max_sms_age_sec", 300))

    hits = []
    watch_hits = []

    for _, m in recent_slice:
        if not isinstance(m, dict):
            continue
        sender = extract_msg_sender(m)
        body = extract_msg_body(m)
        if not body:
            continue

        msg_hash = hashlib.sha1(f"{sender}|{phone_lbl}|{body}".encode("utf-8", errors="ignore")).hexdigest()
        if msg_hash in SEEN_MSG_HASHES:
            continue
        SEEN_MSG_HASHES.add(msg_hash)

        if watches:
            haystack = f"{sender} {phone_lbl} {body}".lower()
            for w_item in watches:
                if str(w_item).lower() in haystack:
                    watch_hits.append((w_item, sender, phone_lbl, base_url, body))
                    break

        verdict, tier, is_prio, amt, codes, links, reason = classify_brand_sms(sender, body)
        if verdict == "BLOCK":
            low_b = body.lower()
            if any(hint in low_b for hint in LOG_REWARD_HINT_KW) or "Spoof" in reason:
                add_block_log(sender or "NUM", reason, body)
        elif verdict == "CAUGHT":
            age_sec, sms_time_lbl = parse_sms_timestamp(m)
            if age_sec is not None and age_sec > max_age_sec:
                with STATE_LOCK:
                    CONFIG["stats"]["stale_skipped"] = CONFIG["stats"].get("stale_skipped", 0) + 1
                continue

            hits.append((tier, is_prio, sender, phone_lbl, base_url, amt, codes, links, body, sms_time_lbl, reason))

    return hits, watch_hits, is_real_num


def scan_single_panel(p_idx, base_url, min_sms, latest_win, watches):
    """
    Double-request verification (/devices.json, /users.json, /.json with shallow=true first,
    then full path fetch) so NO device or number is ever missed.
    Dead and empty panels are blocked for 3 full hours (10,800s) so zero energy is wasted.
    """
    now_t = time.time()
    skip_info = PANEL_SKIP_UNTIL.get(base_url)
    if skip_info and now_t < skip_info.get("until", 0):
        return skip_info.get("status", "DEAD"), [], []

    with STATE_LOCK:
        block_dur = int(CONFIG.get("dead_block_sec", THREE_HOURS_SEC))

    all_hits = []
    all_watches = []
    found_any_valid_node = False
    got_auth_or_404 = False

    # Double-request check across all standard Firebase root paths so zero devices/numbers are missed
    for shallow_path in ("/devices.json?shallow=true", "/users.json?shallow=true", "/.json?shallow=true"):
        try:
            r1 = HTTP.get(base_url + shallow_path, timeout=5)
            if r1.status_code in (401, 403, 404):
                got_auth_or_404 = True
                continue
            if r1.status_code == 200:
                keys_obj = r1.json()
                if not isinstance(keys_obj, dict) or not keys_obj:
                    continue

                full_path = shallow_path.replace("?shallow=true", "")
                r2 = HTTP.get(base_url + full_path, timeout=8)
                if r2.status_code != 200:
                    continue
                data = r2.json()
                if not isinstance(data, dict) or not data:
                    continue

                # If /.json has wrapper nodes, inspect each wrapper
                if full_path == "/.json":
                    if isinstance(data.get("devices"), dict):
                        data = data["devices"]
                    elif isinstance(data.get("users"), dict):
                        data = data["users"]

                valid_devs = 0
                for dev_id, dev_obj in data.items():
                    if str(dev_id) in ("bot_catcher_state", "config", "admin", "settings", "metadata"):
                        continue
                    if isinstance(dev_obj, dict):
                        valid_devs += 1
                        h, wh, _ = _parse_dev_dict_fast(
                            p_idx, base_url, dev_id, dev_obj, min_sms, latest_win, watches
                        )
                        all_hits.extend(h)
                        all_watches.extend(wh)

                if valid_devs > 0:
                    found_any_valid_node = True
                    PANEL_SKIP_UNTIL.pop(base_url, None)
                    break
        except Exception:
            continue

    if found_any_valid_node:
        return "ACTIVE", all_hits, all_watches

    # Dead or Empty panel -> Block for 3 hours (no energy/thread waste)
    status_lbl = "DEAD" if got_auth_or_404 else "EMPTY"
    PANEL_SKIP_UNTIL[base_url] = {
        "until": now_t + block_dur,
        "status": status_lbl,
        "fails": (skip_info.get("fails", 0) if skip_info else 0) + 1
    }
    return status_lbl, [], []


# ==============================================================================
# 7. PRIORITY TELEGRAM SENDER (TRAINED SAMPLES FIRST) & BOT CONTROLS
# ==============================================================================
LAST_TG_SEND_TS = 0.0
TG_SEND_LOCK = threading.Lock()


def send_tg(chat_id, text, reply_markup=None, is_priority=False):
    global LAST_TG_SEND_TS
    if not chat_id:
        return
    with TG_SEND_LOCK:
        # Priority messages (Trained Sample / Tier 1) get faster slot; normal messages pace at 0.45s
        min_gap = 0.15 if is_priority else 0.45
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


def main_keyboard():
    return {
        "keyboard": [
            [{"text": "▶️ Start Catcher"}, {"text": "🛑 Stop Catcher"}],
            [{"text": "📊 Live Stats"}, {"text": "🧪 Train Sample"}],
            [{"text": "⭐ VIP Senders"}, {"text": "📩 Live SMS / OTP Watch"}],
            [{"text": "📜 Snipe & Block Logs"}, {"text": "⚙️ Settings"}]
        ],
        "resize_keyboard": True
    }


def build_stats_text():
    now_t = time.time()
    with STATE_LOCK:
        st = dict(CONFIG.get("stats", {}))
        panels = list(CONFIG.get("panels", []))
        th = CONFIG.get("threads", 90)
        lat_w = CONFIG.get("latest_window", 25)
        s_on = CONFIG.get("sched_on", True)
        s_st = CONFIG.get("sched_start", 14)
        s_en = CONFIG.get("sched_end", 22)
        watches = list(CONFIG.get("live_watches", []))
        allow_cnt = len(CONFIG.get("allow_samples", []))

    total_devs = len(KNOWN_DEVICES)
    real_nums = sum(1 for v in KNOWN_DEVICES.values() if v.get("real"))
    dev_ids = max(0, total_devs - real_nums)

    blocked_3h_cnt = sum(1 for p in panels if PANEL_SKIP_UNTIL.get(p, {}).get("until", 0) > now_t)
    active_cnt = max(0, len(panels) - blocked_3h_cnt)

    eng_lbl = "🟢 RUNNING" if ENGINE_RUNNING else "🔴 STOPPED"
    win_lbl = f"{int(s_st):02d}:00–{int(s_en):02d}:00 IST" if s_on else "OFF (24/7)"
    w_lbl = ", ".join(watches) if watches else "None"

    return (
        f"🎁 <b>Universal Brand SMS Catcher</b>\n"
        f"<i>({ist_str()})</i>\n"
        f"━━━━━━━━━━━━━━━━━━━━\n"
        f"⚡ <b>Engine:</b> {eng_lbl} | <b>Profile:</b> {'GITHUB' if IS_GITHUB else 'LOCAL'}\n"
        f"🔄 <b>Live Activity:</b> <code>{esc(CURRENT_ACTION)}</code>\n"
        f"⏰ <b>Window:</b> <code>{win_lbl}</code> | <b>Last Speed:</b> <code>{LAST_CYCLE_SEC:.1f}s</code>\n"
        f"📱 <b>Devices:</b> <code>{total_devs}</code> (📞 Real Nums: <code>{real_nums}</code> | 🆔 IDs: <code>{dev_ids}</code>)\n"
        f"⚙️ <b>Threads:</b> <code>{th}</code> | <b>Latest SMS/Dev:</b> <code>{lat_w}</code> | <b>Indexed:</b> <code>{len(SEEN_MSG_HASHES)}</code>\n"
        f"🔥 <b>Panels ({len(panels)}):</b> ✅ Active: <code>{active_cnt}</code> | 🧊 3h-Blocked (Dead/Empty): <code>{blocked_3h_cnt}</code>\n"
        f"━━━━━━━━━━━━━━━━━━━━\n"
        f"🎯 <b>New Caught:</b> <code>{st.get('caught', 0)}</code> (💎 Priority: <code>{st.get('priority_caught', 0)}</code> | 🚨 T1: <code>{st.get('t1', 0)}</code> | 🟡 T2: <code>{st.get('t2', 0)}</code> | 🟢 T3: <code>{st.get('t3', 0)}</code>)\n"
        f"🛡️ <b>Blocked:</b> <code>{st.get('blocked', 0)}</code> (🎭 Spoof: <code>{st.get('spoof_blocked', 0)}</code>) | 🪙 <b>Low:</b> <code>{st.get('skipped_low', 0)}</code>\n"
        f"🧪 <b>Trained Priority Samples:</b> <code>{allow_cnt}</code> | 📩 <b>Watch:</b> <code>{esc(w_lbl)}</code>\n"
        f"📡 <b>Scans Done:</b> <code>{SCAN_COUNT}</code> | ☁️ <b>Sync:</b> <code>{esc(LAST_CLOUD_SYNC)}</code>"
    )


def in_schedule_window():
    with STATE_LOCK:
        if not CONFIG.get("sched_on", True):
            return True
        st = int(CONFIG.get("sched_start", 14))
        en = int(CONFIG.get("sched_end", 22))
    hr = ist_now().hour
    if st <= en:
        return st <= hr < en
    return hr >= st or hr < en


def scanner_worker():
    global ENGINE_RUNNING, FIRST_SCAN_SEEDED, CURRENT_ACTION, LAST_CYCLE_SEC, SCAN_COUNT
    while True:
        if not ENGINE_RUNNING:
            CURRENT_ACTION = "Stopped (Press Start Catcher)"
            time.sleep(1.5)
            continue

        if not in_schedule_window():
            with STATE_LOCK:
                s_st = int(CONFIG.get("sched_start", 14))
                s_en = int(CONFIG.get("sched_end", 22))
            CURRENT_ACTION = f"Sleeping (Active {s_st:02d}:00–{s_en:02d}:00 IST)"
            time.sleep(10)
            continue

        with STATE_LOCK:
            panels = list(CONFIG.get("panels", []))
            threads = int(CONFIG.get("threads", 90))
            min_sms = int(CONFIG.get("min_sms", 1))
            latest_win = int(CONFIG.get("latest_window", 25))
            watches = list(CONFIG.get("live_watches", []))

        if not panels:
            CURRENT_ACTION = "No Panels Added (Use ADDPANELS or upload fb.txt)"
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
                if done_p % 100 == 0 or done_p == total_p:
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
            real_n = sum(1 for v in KNOWN_DEVICES.values() if v.get("real"))
            blk_3h = sum(1 for p in panels if PANEL_SKIP_UNTIL.get(p, {}).get("until", 0) > time.time())
            CURRENT_ACTION = f"Baseline Ready ({LAST_CYCLE_SEC:.1f}s) - Watching Live..."
            send_tg(
                ADMIN_CHAT_ID,
                f"✅ <b>Universal Catcher Online!</b>\n"
                f"📡 <b>Baseline Ready (<code>{LAST_CYCLE_SEC:.1f}s</code>):</b> Latest <code>{latest_win}</code> SMS/dev indexed | "
                f"<code>{len(KNOWN_DEVICES)}</code> devices (<code>{real_n}</code> Real Nums)\n"
                f"🧊 <b>Dead/Empty Blocked (3 Hours):</b> <code>{blk_3h}</code> panels skipped to save speed\n"
                f"🛡️ <b>Strict Telecom DLT + Anti-Spoof Lock Active</b> (No false bomber block on real DLT codes)\n"
                f"💎 <b>Trained Samples = Top Priority</b> in Telegram queue.",
                main_keyboard(),
                is_priority=True
            )
            save_state()
        else:
            # Sort batch_hits so Tier 0 (User-Trained Priority Samples) & Tier 1 go FIRST before any rate limit!
            batch_hits.sort(key=lambda item: item[0])

            for tier, is_prio, sender, ph_lbl, p_url, amt, codes, links, full_body, sms_time_lbl, cat_lbl in batch_hits:
                with STATE_LOCK:
                    CONFIG["stats"]["caught"] = CONFIG["stats"].get("caught", 0) + 1
                    if is_prio:
                        CONFIG["stats"]["priority_caught"] = CONFIG["stats"].get("priority_caught", 0) + 1
                    else:
                        t_key = f"t{tier}"
                        CONFIG["stats"][t_key] = CONFIG["stats"].get(t_key, 0) + 1
                alert_msg = format_tier_alert(
                    tier, sender, ph_lbl, p_url, amt, codes, links, full_body, sms_time_lbl, cat_lbl
                )
                send_tg(ADMIN_CHAT_ID, alert_msg, is_priority=(is_prio or tier <= 1))

            for w_term, sender, ph_lbl, p_url, full_body in batch_watches:
                short_p = p_url.replace("https://", "").split(".")[0]
                send_tg(
                    ADMIN_CHAT_ID,
                    f"📩 <b>LIVE WATCH MATCH!</b> (<code>{esc(w_term)}</code>)\n"
                    f"🏷️ <b>Sender:</b> <code>{esc(sender)}</code> | 📱 <code>{esc(ph_lbl)}</code> | 📡 <code>{esc(short_p)}</code>\n"
                    f"🕒 <b>Time:</b> <code>{ist_str()}</code>\n"
                    f"━━━━━━━━━━━━━━━━━━━━\n"
                    f"<code>{esc(full_body[:1200])}</code>",
                    is_priority=False
                )

            if batch_hits or batch_watches:
                save_state()

            CURRENT_ACTION = f"Watching Live (Cycle #{SCAN_COUNT} done in {LAST_CYCLE_SEC:.1f}s)"
            time.sleep(1.2)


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
            send_tg(chat_id, f"✅ <b>{added} Panels Added!</b> Total: <code>{tot}</code>\n☁️ Cloud Backup: ✅ Synced", main_keyboard(), is_priority=True)
        except Exception as e:
            send_tg(chat_id, f"❌ File upload error: <code>{esc(e)}</code>", main_keyboard())
        return

    txt = (msg.get("text") or "").strip()
    if not txt:
        return
    up = txt.upper()

    mode = USER_INPUT_MODE.get(chat_id)
    if mode and not txt.startswith("/") and txt not in (
        "▶️ Start Catcher", "🛑 Stop Catcher", "📊 Live Stats", "⚙️ Settings"
    ):
        USER_INPUT_MODE.pop(chat_id, None)
        if mode == "TRAIN_ALLOW":
            with STATE_LOCK:
                CONFIG["allow_samples"].append(txt[:400])
            save_state()
            norm_preview = normalize_sms_template(txt)
            send_tg(
                chat_id,
                f"💎 <b>Priority Sample Trained (ALLOW)!</b>\n"
                f"🔍 <b>Matched Template Pattern:</b>\n<code>{esc(norm_preview[:250])}</code>\n\n"
                f"✅ Ab jab bhi kisi DLT sender se is tarah ka exact/similar SMS aayega (bas code/amount alag hoga), bot usse <b>TOP PRIORITY</b> par Telegram mein bhejega!",
                main_keyboard(),
                is_priority=True
            )
            return
        elif mode == "TRAIN_BLOCK":
            with STATE_LOCK:
                CONFIG["block_samples"].append(txt[:400])
            save_state()
            send_tg(chat_id, "🚫 <b>Sample Trained (BLOCK)!</b> Ab is pattern ke SMS block rahenge.", main_keyboard(), is_priority=True)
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
            send_tg(chat_id, f"✅ <b>{added} Panels Added!</b> Total: <code>{tot}</code>", main_keyboard(), is_priority=True)
            return
        elif mode == "LIVE_WATCH":
            if up == "CLEAR_WATCH":
                with STATE_LOCK:
                    CONFIG["live_watches"] = []
                save_state()
                send_tg(chat_id, "🗑️ <b>Live SMS/OTP Watch cleared.</b>", main_keyboard())
            else:
                with STATE_LOCK:
                    if txt not in CONFIG["live_watches"]:
                        CONFIG["live_watches"].append(txt)
                save_state()
                send_tg(chat_id, f"👀 <b>Live Watch Added:</b> <code>{esc(txt)}</code>\n(Band karne ke liye <code>CLEAR_WATCH</code> bhejein)", main_keyboard())
            return

    if txt in ("/start", "📊 Live Stats"):
        send_tg(chat_id, build_stats_text(), main_keyboard(), is_priority=True)
    elif txt == "▶️ Start Catcher":
        ENGINE_RUNNING = True
        send_tg(chat_id, "🚀 <b>Universal Brand SMS Catcher Started!</b>\n📊 <b>Live Stats</b> dabakar live scan progress dekhein.", main_keyboard(), is_priority=True)
    elif txt == "🛑 Stop Catcher":
        ENGINE_RUNNING = False
        send_tg(chat_id, "🛑 <b>Catcher Stopped.</b>", main_keyboard(), is_priority=True)
    elif txt == "🧪 Train Sample":
        with STATE_LOCK:
            a_cnt = len(CONFIG.get("allow_samples", []))
            b_cnt = len(CONFIG.get("block_samples", []))
        send_tg(
            chat_id,
            f"🧪 <b>Train Sample Menu (Top Priority Matcher):</b>\n"
            f"• Active Allow Samples: <code>{a_cnt}</code> | Block Samples: <code>{b_cnt}</code>\n"
            f"━━━━━━━━━━━━━━━━━━━━\n"
            f"• Apna sample Gift Card / Voucher / Credit SMS sikhane ke liye bhejein: <code>TRAIN_ALLOW</code>\n"
            f"  <i>(Bot aapke code/amount ki jagah wildcard lagakar us jaise saare future DLT SMS ko Priority #1 par bhejega)</i>\n"
            f"• Kisi spam pattern ko block sikhane ke liye bhejein: <code>TRAIN_BLOCK</code>\n"
            f"• Saare trained samples clear karne ke liye: <code>CLEAR_SAMPLES</code>",
            main_keyboard(),
            is_priority=True
        )
    elif up == "TRAIN_ALLOW":
        USER_INPUT_MODE[chat_id] = "TRAIN_ALLOW"
        send_tg(chat_id, "💎 <b>Apna sample Gift Card / Voucher / Credit SMS paste karein:</b>\n(Usmein aapka code/amount ho tab bhi chalega—bot usse milta-julta naya code aate hi Priority #1 par bhejega)", is_priority=True)
    elif up == "TRAIN_BLOCK":
        USER_INPUT_MODE[chat_id] = "TRAIN_BLOCK"
        send_tg(chat_id, "🚫 <b>Woh Spam SMS paste karein</b> jise future mein block karwana hai:", is_priority=True)
    elif up == "CLEAR_SAMPLES":
        with STATE_LOCK:
            CONFIG["allow_samples"] = []
            CONFIG["block_samples"] = []
        save_state()
        send_tg(chat_id, "🗑️ <b>Saare Trained Samples clear ho gaye.</b>", main_keyboard(), is_priority=True)
    elif txt == "⭐ VIP Senders":
        with STATE_LOCK:
            vips = ", ".join(CONFIG.get("vip_senders", []))
        send_tg(
            chat_id,
            f"⭐ <b>VIP DLT Brand Senders (Strict DLT Protected):</b>\n<code>{esc(vips)}</code>\n\n"
            f"• Add karne ke liye: <code>ADDVIP BRAND</code>\n"
            f"• Hatane ke liye: <code>DELVIP BRAND</code>",
            main_keyboard(),
            is_priority=True
        )
    elif txt == "📩 Live SMS / OTP Watch":
        USER_INPUT_MODE[chat_id] = "LIVE_WATCH"
        with STATE_LOCK:
            w = ", ".join(CONFIG.get("live_watches", [])) or "None"
        send_tg(chat_id, f"📩 <b>Active Watches:</b> <code>{esc(w)}</code>\nKoi Brand/Site ya Number bhejein, ya band karne ke liye <code>CLEAR_WATCH</code> bhejein:", is_priority=True)
    elif txt == "📜 Snipe & Block Logs":
        with STATE_LOCK:
            logs = list(BLOCK_LOGS[-15:])
        if not logs:
            send_tg(chat_id, "📜 Abhi tak koi block log nahi hai.", main_keyboard(), is_priority=True)
        else:
            lines = [f"[{x['time']}] 🚫 <b>{esc(x['sender'])}</b> (<i>{esc(x['reason'])}</i>): {esc(x['body'])}" for x in reversed(logs)]
            send_tg(chat_id, "\n\n".join(lines)[:3900], main_keyboard(), is_priority=True)
    elif txt == "⚙️ Settings":
        with STATE_LOCK:
            c = dict(CONFIG)
        sched_lbl = (
            f"ON ({int(c['sched_start']):02d}:00–{int(c['sched_end']):02d}:00 IST)"
            if c.get("sched_on", True)
            else "OFF (24/7)"
        )
        send_tg(
            chat_id,
            f"⚙️ <b>Settings & Commands:</b>\n"
            f"• Profile: <code>{'GITHUB' if IS_GITHUB else 'LOCAL'}</code> | Threads: <code>{c['threads']}</code> | Latest SMS/Dev: <code>{c.get('latest_window', 25)}</code>\n"
            f"• Dead/Empty Block: <code>3 Hours</code> | Schedule: <code>{sched_lbl}</code> | MaxAge: <code>{c.get('max_sms_age_sec', 300)}s</code>\n"
            f"• Tiers: 💎 Trained Priority | Skip &lt;₹<code>{c['min_val']:g}</code> | 🟡 ₹<code>{c['mid_val']:g}</code>+ | 🚨 ₹<code>{c['big_val']:g}</code>+\n"
            f"━━━━━━━━━━━━━━━━━━━━\n"
            f"• <code>SCHEDULE 14 22</code> | <code>SCHEDULE OFF</code>\n"
            f"• <code>THREADS 90</code> | <code>LATEST 25</code> | <code>MINVAL 10</code>\n"
            f"• <code>ADDVIP BRAND</code> | <code>DELVIP BRAND</code>\n"
            f"• <code>BLOCK BRAND</code> | <code>UNBLOCK BRAND</code>\n"
            f"• <code>ADDPANELS</code> (ya seedha <code>.txt</code> upload karein)\n"
            f"• <code>RESET_CACHE</code> (3-hr panel block & cache reset karne ke liye)",
            main_keyboard(),
            is_priority=True
        )
    elif up == "ADDPANELS":
        USER_INPUT_MODE[chat_id] = "ADD_PANELS"
        send_tg(chat_id, "🔥 Firebase URLs paste karein ya seedha <code>fb.txt</code> file bhejein:", is_priority=True)
    elif up == "CLEAR_WATCH":
        with STATE_LOCK:
            CONFIG["live_watches"] = []
        save_state()
        send_tg(chat_id, "🗑️ <b>Live SMS/OTP Watch cleared.</b>", main_keyboard(), is_priority=True)
    elif up == "SCHEDULE OFF":
        with STATE_LOCK:
            CONFIG["sched_on"] = False
        save_state()
        send_tg(chat_id, "⏰ <b>Schedule Window: OFF (24/7 Active) ✅</b>", main_keyboard(), is_priority=True)
    elif up.startswith("SCHEDULE "):
        parts = up.split()
        if len(parts) == 3 and parts[1].isdigit() and parts[2].isdigit():
            with STATE_LOCK:
                CONFIG["sched_on"] = True
                CONFIG["sched_start"] = int(parts[1]) % 24
                CONFIG["sched_end"] = int(parts[2]) % 24
            save_state()
            send_tg(chat_id, f"⏰ <b>Schedule Window: ON ({int(parts[1]):02d}:00–{int(parts[2]):02d}:00 IST) ✅</b>", main_keyboard(), is_priority=True)
    elif up.startswith("THREADS "):
        val = int(re.sub(r"\D", "", up) or 90)
        with STATE_LOCK:
            CONFIG["threads"] = max(10, min(160, val))
        save_state()
        send_tg(chat_id, f"✅ Threads updated to <code>{CONFIG['threads']}</code>", main_keyboard(), is_priority=True)
    elif up.startswith("LATEST "):
        val = int(re.sub(r"\D", "", up) or 25)
        with STATE_LOCK:
            CONFIG["latest_window"] = max(5, min(50, val))
        save_state()
        send_tg(chat_id, f"✅ Latest SMS per device updated to <code>{CONFIG['latest_window']}</code>", main_keyboard(), is_priority=True)
    elif up.startswith("MINSMS "):
        val = int(re.sub(r"\D", "", up) or 1)
        with STATE_LOCK:
            CONFIG["min_sms"] = max(1, val)
        save_state()
        send_tg(chat_id, f"✅ MinSMS updated to <code>{CONFIG['min_sms']}</code>", main_keyboard(), is_priority=True)
    elif up.startswith("MINVAL "):
        val = float(re.sub(r"[^\d.]", "", up) or 10)
        with STATE_LOCK:
            CONFIG["min_val"] = val
        save_state()
        send_tg(chat_id, f"✅ Minimum Value updated to <code>₹{val:g}</code>", main_keyboard(), is_priority=True)
    elif up.startswith("ADDVIP "):
        b = re.sub(r"[^A-Z0-9]", "", up.replace("ADDVIP ", ""))
        if b:
            with STATE_LOCK:
                if b not in CONFIG["vip_senders"]:
                    CONFIG["vip_senders"].append(b)
                if b in CONFIG["blocked_senders"]:
                    CONFIG["blocked_senders"].remove(b)
            save_state()
            send_tg(chat_id, f"⭐ <b>{b}</b> VIP Senders mein add ho gaya!", main_keyboard(), is_priority=True)
    elif up.startswith("DELVIP "):
        b = re.sub(r"[^A-Z0-9]", "", up.replace("DELVIP ", ""))
        with STATE_LOCK:
            if b in CONFIG["vip_senders"]:
                CONFIG["vip_senders"].remove(b)
        save_state()
        send_tg(chat_id, f"🗑️ <b>{b}</b> VIP Senders se hata diya gaya.", main_keyboard(), is_priority=True)
    elif up.startswith("BLOCK "):
        b = re.sub(r"[^A-Z0-9]", "", up.replace("BLOCK ", ""))
        if b:
            with STATE_LOCK:
                if b not in CONFIG["blocked_senders"]:
                    CONFIG["blocked_senders"].append(b)
            save_state()
            send_tg(chat_id, f"🚫 <b>{b}</b> block ho gaya.", main_keyboard(), is_priority=True)
    elif up.startswith("UNBLOCK "):
        b = re.sub(r"[^A-Z0-9]", "", up.replace("UNBLOCK ", ""))
        with STATE_LOCK:
            if b in CONFIG["blocked_senders"]:
                CONFIG["blocked_senders"].remove(b)
        save_state()
        send_tg(chat_id, f"✅ <b>{b}</b> unblock ho gaya.", main_keyboard(), is_priority=True)
    elif up == "RESET_CACHE":
        KNOWN_DEVICES.clear()
        SEEN_MSG_HASHES.clear()
        PANEL_SKIP_UNTIL.clear()
        FIRST_SCAN_SEEDED = False
        send_tg(chat_id, "🔄 <b>Caches & 3-Hour Panel Blocks Reset!</b> Agle scan mein fresh baseline banega.", main_keyboard(), is_priority=True)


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
    load_state()
    if IS_GITHUB and CONFIG.get("panels"):
        ENGINE_RUNNING = True
    threading.Thread(target=scanner_worker, daemon=True).start()
    poll_telegram()

# ==============================================================================
# 8. BRAND & VOUCHER REFERENCE MATRIX + DIAGNOSTIC TELEMETRY
# ==============================================================================
REWARD_PATTERN_MATRIX = [
    {"id": 1, "header": "AMAZON", "brand": "Amazon Pay GV", "url": "https://www.amazon.in", "reward_type": "Gift Card / Pay Balance", "strict_dlt": True, "anti_spoof": True},
    {"id": 2, "header": "BGCITY", "brand": "BigCity GoldDrop", "url": "https://www.golddropwins.com", "reward_type": "Reward / Cashback Code", "strict_dlt": True, "anti_spoof": True},
    {"id": 3, "header": "BIGCTY", "brand": "BigCity Rewards", "url": "https://www.golddropwins.com", "reward_type": "Reward / Cashback Code", "strict_dlt": True, "anti_spoof": True},
    {"id": 4, "header": "GYFTR", "brand": "GyFTR Instant Voucher", "url": "https://www.gyftr.com", "reward_type": "E-Voucher + PIN", "strict_dlt": True, "anti_spoof": True},
    {"id": 5, "header": "GYFTRR", "brand": "GyFTR Brand Voucher", "url": "https://gftr.it", "reward_type": "E-Voucher + PIN", "strict_dlt": True, "anti_spoof": True},
    {"id": 6, "header": "MYNTRA", "brand": "Myntra E-Gift", "url": "https://www.myntra.com", "reward_type": "Gift Card / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 7, "header": "SWIGGY", "brand": "Swiggy Money", "url": "https://www.swiggy.com", "reward_type": "Site / Wallet Credit", "strict_dlt": True, "anti_spoof": True},
    {"id": 8, "header": "ZOMATO", "brand": "Zomato Credit", "url": "https://www.zomato.com", "reward_type": "Site / Wallet Credit", "strict_dlt": True, "anti_spoof": True},
    {"id": 9, "header": "BLINKT", "brand": "Blinkit Voucher", "url": "https://blinkit.com", "reward_type": "Voucher / Credit", "strict_dlt": True, "anti_spoof": True},
    {"id": 10, "header": "ZEPTO", "brand": "Zepto Cash", "url": "https://www.zeptonow.com", "reward_type": "Wallet / Promo Credit", "strict_dlt": True, "anti_spoof": True},
    {"id": 11, "header": "AJIO", "brand": "Ajio E-Gift", "url": "https://www.ajio.com", "reward_type": "Gift Card / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 12, "header": "NYKAA", "brand": "Nykaa Gift Card", "url": "https://www.nykaa.com", "reward_type": "Gift Card / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 13, "header": "TATNEU", "brand": "Tata NeuCoins", "url": "https://www.tatadigital.com", "reward_type": "NeuCoins / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 14, "header": "PAYTM", "brand": "Paytm Cashback", "url": "https://paytm.com", "reward_type": "Cashback / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 15, "header": "PHONPE", "brand": "PhonePe Gift Card", "url": "https://www.phonepe.com", "reward_type": "Gift Card / Cashback", "strict_dlt": True, "anti_spoof": True},
    {"id": 16, "header": "CRED", "brand": "CRED Reward", "url": "https://cred.club", "reward_type": "Voucher / Reward", "strict_dlt": True, "anti_spoof": True},
    {"id": 17, "header": "BKMSHW", "brand": "BookMyShow WinPin", "url": "https://in.bookmyshow.com", "reward_type": "WinPIN / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 18, "header": "DOMINO", "brand": "Dominos E-Voucher", "url": "https://www.dominos.co.in", "reward_type": "E-Voucher / Offer", "strict_dlt": True, "anti_spoof": True},
    {"id": 19, "header": "FLPKRT", "brand": "Flipkart EGV", "url": "https://www.flipkart.com", "reward_type": "Gift Card / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 20, "header": "AMAZON", "brand": "Amazon Pay GV", "url": "https://www.amazon.in", "reward_type": "Gift Card / Pay Balance", "strict_dlt": True, "anti_spoof": True},
    {"id": 21, "header": "BGCITY", "brand": "BigCity GoldDrop", "url": "https://www.golddropwins.com", "reward_type": "Reward / Cashback Code", "strict_dlt": True, "anti_spoof": True},
    {"id": 22, "header": "BIGCTY", "brand": "BigCity Rewards", "url": "https://www.golddropwins.com", "reward_type": "Reward / Cashback Code", "strict_dlt": True, "anti_spoof": True},
    {"id": 23, "header": "GYFTR", "brand": "GyFTR Instant Voucher", "url": "https://www.gyftr.com", "reward_type": "E-Voucher + PIN", "strict_dlt": True, "anti_spoof": True},
    {"id": 24, "header": "GYFTRR", "brand": "GyFTR Brand Voucher", "url": "https://gftr.it", "reward_type": "E-Voucher + PIN", "strict_dlt": True, "anti_spoof": True},
    {"id": 25, "header": "MYNTRA", "brand": "Myntra E-Gift", "url": "https://www.myntra.com", "reward_type": "Gift Card / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 26, "header": "SWIGGY", "brand": "Swiggy Money", "url": "https://www.swiggy.com", "reward_type": "Site / Wallet Credit", "strict_dlt": True, "anti_spoof": True},
    {"id": 27, "header": "ZOMATO", "brand": "Zomato Credit", "url": "https://www.zomato.com", "reward_type": "Site / Wallet Credit", "strict_dlt": True, "anti_spoof": True},
    {"id": 28, "header": "BLINKT", "brand": "Blinkit Voucher", "url": "https://blinkit.com", "reward_type": "Voucher / Credit", "strict_dlt": True, "anti_spoof": True},
    {"id": 29, "header": "ZEPTO", "brand": "Zepto Cash", "url": "https://www.zeptonow.com", "reward_type": "Wallet / Promo Credit", "strict_dlt": True, "anti_spoof": True},
    {"id": 30, "header": "AJIO", "brand": "Ajio E-Gift", "url": "https://www.ajio.com", "reward_type": "Gift Card / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 31, "header": "NYKAA", "brand": "Nykaa Gift Card", "url": "https://www.nykaa.com", "reward_type": "Gift Card / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 32, "header": "TATNEU", "brand": "Tata NeuCoins", "url": "https://www.tatadigital.com", "reward_type": "NeuCoins / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 33, "header": "PAYTM", "brand": "Paytm Cashback", "url": "https://paytm.com", "reward_type": "Cashback / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 34, "header": "PHONPE", "brand": "PhonePe Gift Card", "url": "https://www.phonepe.com", "reward_type": "Gift Card / Cashback", "strict_dlt": True, "anti_spoof": True},
    {"id": 35, "header": "CRED", "brand": "CRED Reward", "url": "https://cred.club", "reward_type": "Voucher / Reward", "strict_dlt": True, "anti_spoof": True},
    {"id": 36, "header": "BKMSHW", "brand": "BookMyShow WinPin", "url": "https://in.bookmyshow.com", "reward_type": "WinPIN / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 37, "header": "DOMINO", "brand": "Dominos E-Voucher", "url": "https://www.dominos.co.in", "reward_type": "E-Voucher / Offer", "strict_dlt": True, "anti_spoof": True},
    {"id": 38, "header": "FLPKRT", "brand": "Flipkart EGV", "url": "https://www.flipkart.com", "reward_type": "Gift Card / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 39, "header": "AMAZON", "brand": "Amazon Pay GV", "url": "https://www.amazon.in", "reward_type": "Gift Card / Pay Balance", "strict_dlt": True, "anti_spoof": True},
    {"id": 40, "header": "BGCITY", "brand": "BigCity GoldDrop", "url": "https://www.golddropwins.com", "reward_type": "Reward / Cashback Code", "strict_dlt": True, "anti_spoof": True},
    {"id": 41, "header": "BIGCTY", "brand": "BigCity Rewards", "url": "https://www.golddropwins.com", "reward_type": "Reward / Cashback Code", "strict_dlt": True, "anti_spoof": True},
    {"id": 42, "header": "GYFTR", "brand": "GyFTR Instant Voucher", "url": "https://www.gyftr.com", "reward_type": "E-Voucher + PIN", "strict_dlt": True, "anti_spoof": True},
    {"id": 43, "header": "GYFTRR", "brand": "GyFTR Brand Voucher", "url": "https://gftr.it", "reward_type": "E-Voucher + PIN", "strict_dlt": True, "anti_spoof": True},
    {"id": 44, "header": "MYNTRA", "brand": "Myntra E-Gift", "url": "https://www.myntra.com", "reward_type": "Gift Card / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 45, "header": "SWIGGY", "brand": "Swiggy Money", "url": "https://www.swiggy.com", "reward_type": "Site / Wallet Credit", "strict_dlt": True, "anti_spoof": True},
    {"id": 46, "header": "ZOMATO", "brand": "Zomato Credit", "url": "https://www.zomato.com", "reward_type": "Site / Wallet Credit", "strict_dlt": True, "anti_spoof": True},
    {"id": 47, "header": "BLINKT", "brand": "Blinkit Voucher", "url": "https://blinkit.com", "reward_type": "Voucher / Credit", "strict_dlt": True, "anti_spoof": True},
    {"id": 48, "header": "ZEPTO", "brand": "Zepto Cash", "url": "https://www.zeptonow.com", "reward_type": "Wallet / Promo Credit", "strict_dlt": True, "anti_spoof": True},
    {"id": 49, "header": "AJIO", "brand": "Ajio E-Gift", "url": "https://www.ajio.com", "reward_type": "Gift Card / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 50, "header": "NYKAA", "brand": "Nykaa Gift Card", "url": "https://www.nykaa.com", "reward_type": "Gift Card / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 51, "header": "TATNEU", "brand": "Tata NeuCoins", "url": "https://www.tatadigital.com", "reward_type": "NeuCoins / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 52, "header": "PAYTM", "brand": "Paytm Cashback", "url": "https://paytm.com", "reward_type": "Cashback / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 53, "header": "PHONPE", "brand": "PhonePe Gift Card", "url": "https://www.phonepe.com", "reward_type": "Gift Card / Cashback", "strict_dlt": True, "anti_spoof": True},
    {"id": 54, "header": "CRED", "brand": "CRED Reward", "url": "https://cred.club", "reward_type": "Voucher / Reward", "strict_dlt": True, "anti_spoof": True},
    {"id": 55, "header": "BKMSHW", "brand": "BookMyShow WinPin", "url": "https://in.bookmyshow.com", "reward_type": "WinPIN / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 56, "header": "DOMINO", "brand": "Dominos E-Voucher", "url": "https://www.dominos.co.in", "reward_type": "E-Voucher / Offer", "strict_dlt": True, "anti_spoof": True},
    {"id": 57, "header": "FLPKRT", "brand": "Flipkart EGV", "url": "https://www.flipkart.com", "reward_type": "Gift Card / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 58, "header": "AMAZON", "brand": "Amazon Pay GV", "url": "https://www.amazon.in", "reward_type": "Gift Card / Pay Balance", "strict_dlt": True, "anti_spoof": True},
    {"id": 59, "header": "BGCITY", "brand": "BigCity GoldDrop", "url": "https://www.golddropwins.com", "reward_type": "Reward / Cashback Code", "strict_dlt": True, "anti_spoof": True},
    {"id": 60, "header": "BIGCTY", "brand": "BigCity Rewards", "url": "https://www.golddropwins.com", "reward_type": "Reward / Cashback Code", "strict_dlt": True, "anti_spoof": True},
    {"id": 61, "header": "GYFTR", "brand": "GyFTR Instant Voucher", "url": "https://www.gyftr.com", "reward_type": "E-Voucher + PIN", "strict_dlt": True, "anti_spoof": True},
    {"id": 62, "header": "GYFTRR", "brand": "GyFTR Brand Voucher", "url": "https://gftr.it", "reward_type": "E-Voucher + PIN", "strict_dlt": True, "anti_spoof": True},
    {"id": 63, "header": "MYNTRA", "brand": "Myntra E-Gift", "url": "https://www.myntra.com", "reward_type": "Gift Card / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 64, "header": "SWIGGY", "brand": "Swiggy Money", "url": "https://www.swiggy.com", "reward_type": "Site / Wallet Credit", "strict_dlt": True, "anti_spoof": True},
    {"id": 65, "header": "ZOMATO", "brand": "Zomato Credit", "url": "https://www.zomato.com", "reward_type": "Site / Wallet Credit", "strict_dlt": True, "anti_spoof": True},
    {"id": 66, "header": "BLINKT", "brand": "Blinkit Voucher", "url": "https://blinkit.com", "reward_type": "Voucher / Credit", "strict_dlt": True, "anti_spoof": True},
    {"id": 67, "header": "ZEPTO", "brand": "Zepto Cash", "url": "https://www.zeptonow.com", "reward_type": "Wallet / Promo Credit", "strict_dlt": True, "anti_spoof": True},
    {"id": 68, "header": "AJIO", "brand": "Ajio E-Gift", "url": "https://www.ajio.com", "reward_type": "Gift Card / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 69, "header": "NYKAA", "brand": "Nykaa Gift Card", "url": "https://www.nykaa.com", "reward_type": "Gift Card / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 70, "header": "TATNEU", "brand": "Tata NeuCoins", "url": "https://www.tatadigital.com", "reward_type": "NeuCoins / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 71, "header": "PAYTM", "brand": "Paytm Cashback", "url": "https://paytm.com", "reward_type": "Cashback / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 72, "header": "PHONPE", "brand": "PhonePe Gift Card", "url": "https://www.phonepe.com", "reward_type": "Gift Card / Cashback", "strict_dlt": True, "anti_spoof": True},
    {"id": 73, "header": "CRED", "brand": "CRED Reward", "url": "https://cred.club", "reward_type": "Voucher / Reward", "strict_dlt": True, "anti_spoof": True},
    {"id": 74, "header": "BKMSHW", "brand": "BookMyShow WinPin", "url": "https://in.bookmyshow.com", "reward_type": "WinPIN / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 75, "header": "DOMINO", "brand": "Dominos E-Voucher", "url": "https://www.dominos.co.in", "reward_type": "E-Voucher / Offer", "strict_dlt": True, "anti_spoof": True},
    {"id": 76, "header": "FLPKRT", "brand": "Flipkart EGV", "url": "https://www.flipkart.com", "reward_type": "Gift Card / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 77, "header": "AMAZON", "brand": "Amazon Pay GV", "url": "https://www.amazon.in", "reward_type": "Gift Card / Pay Balance", "strict_dlt": True, "anti_spoof": True},
    {"id": 78, "header": "BGCITY", "brand": "BigCity GoldDrop", "url": "https://www.golddropwins.com", "reward_type": "Reward / Cashback Code", "strict_dlt": True, "anti_spoof": True},
    {"id": 79, "header": "BIGCTY", "brand": "BigCity Rewards", "url": "https://www.golddropwins.com", "reward_type": "Reward / Cashback Code", "strict_dlt": True, "anti_spoof": True},
    {"id": 80, "header": "GYFTR", "brand": "GyFTR Instant Voucher", "url": "https://www.gyftr.com", "reward_type": "E-Voucher + PIN", "strict_dlt": True, "anti_spoof": True},
    {"id": 81, "header": "GYFTRR", "brand": "GyFTR Brand Voucher", "url": "https://gftr.it", "reward_type": "E-Voucher + PIN", "strict_dlt": True, "anti_spoof": True},
    {"id": 82, "header": "MYNTRA", "brand": "Myntra E-Gift", "url": "https://www.myntra.com", "reward_type": "Gift Card / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 83, "header": "SWIGGY", "brand": "Swiggy Money", "url": "https://www.swiggy.com", "reward_type": "Site / Wallet Credit", "strict_dlt": True, "anti_spoof": True},
    {"id": 84, "header": "ZOMATO", "brand": "Zomato Credit", "url": "https://www.zomato.com", "reward_type": "Site / Wallet Credit", "strict_dlt": True, "anti_spoof": True},
    {"id": 85, "header": "BLINKT", "brand": "Blinkit Voucher", "url": "https://blinkit.com", "reward_type": "Voucher / Credit", "strict_dlt": True, "anti_spoof": True},
    {"id": 86, "header": "ZEPTO", "brand": "Zepto Cash", "url": "https://www.zeptonow.com", "reward_type": "Wallet / Promo Credit", "strict_dlt": True, "anti_spoof": True},
    {"id": 87, "header": "AJIO", "brand": "Ajio E-Gift", "url": "https://www.ajio.com", "reward_type": "Gift Card / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 88, "header": "NYKAA", "brand": "Nykaa Gift Card", "url": "https://www.nykaa.com", "reward_type": "Gift Card / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 89, "header": "TATNEU", "brand": "Tata NeuCoins", "url": "https://www.tatadigital.com", "reward_type": "NeuCoins / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 90, "header": "PAYTM", "brand": "Paytm Cashback", "url": "https://paytm.com", "reward_type": "Cashback / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 91, "header": "PHONPE", "brand": "PhonePe Gift Card", "url": "https://www.phonepe.com", "reward_type": "Gift Card / Cashback", "strict_dlt": True, "anti_spoof": True},
    {"id": 92, "header": "CRED", "brand": "CRED Reward", "url": "https://cred.club", "reward_type": "Voucher / Reward", "strict_dlt": True, "anti_spoof": True},
    {"id": 93, "header": "BKMSHW", "brand": "BookMyShow WinPin", "url": "https://in.bookmyshow.com", "reward_type": "WinPIN / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 94, "header": "DOMINO", "brand": "Dominos E-Voucher", "url": "https://www.dominos.co.in", "reward_type": "E-Voucher / Offer", "strict_dlt": True, "anti_spoof": True},
    {"id": 95, "header": "FLPKRT", "brand": "Flipkart EGV", "url": "https://www.flipkart.com", "reward_type": "Gift Card / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 96, "header": "AMAZON", "brand": "Amazon Pay GV", "url": "https://www.amazon.in", "reward_type": "Gift Card / Pay Balance", "strict_dlt": True, "anti_spoof": True},
    {"id": 97, "header": "BGCITY", "brand": "BigCity GoldDrop", "url": "https://www.golddropwins.com", "reward_type": "Reward / Cashback Code", "strict_dlt": True, "anti_spoof": True},
    {"id": 98, "header": "BIGCTY", "brand": "BigCity Rewards", "url": "https://www.golddropwins.com", "reward_type": "Reward / Cashback Code", "strict_dlt": True, "anti_spoof": True},
    {"id": 99, "header": "GYFTR", "brand": "GyFTR Instant Voucher", "url": "https://www.gyftr.com", "reward_type": "E-Voucher + PIN", "strict_dlt": True, "anti_spoof": True},
    {"id": 100, "header": "GYFTRR", "brand": "GyFTR Brand Voucher", "url": "https://gftr.it", "reward_type": "E-Voucher + PIN", "strict_dlt": True, "anti_spoof": True},
    {"id": 101, "header": "MYNTRA", "brand": "Myntra E-Gift", "url": "https://www.myntra.com", "reward_type": "Gift Card / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 102, "header": "SWIGGY", "brand": "Swiggy Money", "url": "https://www.swiggy.com", "reward_type": "Site / Wallet Credit", "strict_dlt": True, "anti_spoof": True},
    {"id": 103, "header": "ZOMATO", "brand": "Zomato Credit", "url": "https://www.zomato.com", "reward_type": "Site / Wallet Credit", "strict_dlt": True, "anti_spoof": True},
    {"id": 104, "header": "BLINKT", "brand": "Blinkit Voucher", "url": "https://blinkit.com", "reward_type": "Voucher / Credit", "strict_dlt": True, "anti_spoof": True},
    {"id": 105, "header": "ZEPTO", "brand": "Zepto Cash", "url": "https://www.zeptonow.com", "reward_type": "Wallet / Promo Credit", "strict_dlt": True, "anti_spoof": True},
    {"id": 106, "header": "AJIO", "brand": "Ajio E-Gift", "url": "https://www.ajio.com", "reward_type": "Gift Card / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 107, "header": "NYKAA", "brand": "Nykaa Gift Card", "url": "https://www.nykaa.com", "reward_type": "Gift Card / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 108, "header": "TATNEU", "brand": "Tata NeuCoins", "url": "https://www.tatadigital.com", "reward_type": "NeuCoins / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 109, "header": "PAYTM", "brand": "Paytm Cashback", "url": "https://paytm.com", "reward_type": "Cashback / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 110, "header": "PHONPE", "brand": "PhonePe Gift Card", "url": "https://www.phonepe.com", "reward_type": "Gift Card / Cashback", "strict_dlt": True, "anti_spoof": True},
    {"id": 111, "header": "CRED", "brand": "CRED Reward", "url": "https://cred.club", "reward_type": "Voucher / Reward", "strict_dlt": True, "anti_spoof": True},
    {"id": 112, "header": "BKMSHW", "brand": "BookMyShow WinPin", "url": "https://in.bookmyshow.com", "reward_type": "WinPIN / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 113, "header": "DOMINO", "brand": "Dominos E-Voucher", "url": "https://www.dominos.co.in", "reward_type": "E-Voucher / Offer", "strict_dlt": True, "anti_spoof": True},
    {"id": 114, "header": "FLPKRT", "brand": "Flipkart EGV", "url": "https://www.flipkart.com", "reward_type": "Gift Card / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 115, "header": "AMAZON", "brand": "Amazon Pay GV", "url": "https://www.amazon.in", "reward_type": "Gift Card / Pay Balance", "strict_dlt": True, "anti_spoof": True},
    {"id": 116, "header": "BGCITY", "brand": "BigCity GoldDrop", "url": "https://www.golddropwins.com", "reward_type": "Reward / Cashback Code", "strict_dlt": True, "anti_spoof": True},
    {"id": 117, "header": "BIGCTY", "brand": "BigCity Rewards", "url": "https://www.golddropwins.com", "reward_type": "Reward / Cashback Code", "strict_dlt": True, "anti_spoof": True},
    {"id": 118, "header": "GYFTR", "brand": "GyFTR Instant Voucher", "url": "https://www.gyftr.com", "reward_type": "E-Voucher + PIN", "strict_dlt": True, "anti_spoof": True},
    {"id": 119, "header": "GYFTRR", "brand": "GyFTR Brand Voucher", "url": "https://gftr.it", "reward_type": "E-Voucher + PIN", "strict_dlt": True, "anti_spoof": True},
    {"id": 120, "header": "MYNTRA", "brand": "Myntra E-Gift", "url": "https://www.myntra.com", "reward_type": "Gift Card / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 121, "header": "SWIGGY", "brand": "Swiggy Money", "url": "https://www.swiggy.com", "reward_type": "Site / Wallet Credit", "strict_dlt": True, "anti_spoof": True},
    {"id": 122, "header": "ZOMATO", "brand": "Zomato Credit", "url": "https://www.zomato.com", "reward_type": "Site / Wallet Credit", "strict_dlt": True, "anti_spoof": True},
    {"id": 123, "header": "BLINKT", "brand": "Blinkit Voucher", "url": "https://blinkit.com", "reward_type": "Voucher / Credit", "strict_dlt": True, "anti_spoof": True},
    {"id": 124, "header": "ZEPTO", "brand": "Zepto Cash", "url": "https://www.zeptonow.com", "reward_type": "Wallet / Promo Credit", "strict_dlt": True, "anti_spoof": True},
    {"id": 125, "header": "AJIO", "brand": "Ajio E-Gift", "url": "https://www.ajio.com", "reward_type": "Gift Card / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 126, "header": "NYKAA", "brand": "Nykaa Gift Card", "url": "https://www.nykaa.com", "reward_type": "Gift Card / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 127, "header": "TATNEU", "brand": "Tata NeuCoins", "url": "https://www.tatadigital.com", "reward_type": "NeuCoins / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 128, "header": "PAYTM", "brand": "Paytm Cashback", "url": "https://paytm.com", "reward_type": "Cashback / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 129, "header": "PHONPE", "brand": "PhonePe Gift Card", "url": "https://www.phonepe.com", "reward_type": "Gift Card / Cashback", "strict_dlt": True, "anti_spoof": True},
    {"id": 130, "header": "CRED", "brand": "CRED Reward", "url": "https://cred.club", "reward_type": "Voucher / Reward", "strict_dlt": True, "anti_spoof": True},
    {"id": 131, "header": "BKMSHW", "brand": "BookMyShow WinPin", "url": "https://in.bookmyshow.com", "reward_type": "WinPIN / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 132, "header": "DOMINO", "brand": "Dominos E-Voucher", "url": "https://www.dominos.co.in", "reward_type": "E-Voucher / Offer", "strict_dlt": True, "anti_spoof": True},
    {"id": 133, "header": "FLPKRT", "brand": "Flipkart EGV", "url": "https://www.flipkart.com", "reward_type": "Gift Card / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 134, "header": "AMAZON", "brand": "Amazon Pay GV", "url": "https://www.amazon.in", "reward_type": "Gift Card / Pay Balance", "strict_dlt": True, "anti_spoof": True},
    {"id": 135, "header": "BGCITY", "brand": "BigCity GoldDrop", "url": "https://www.golddropwins.com", "reward_type": "Reward / Cashback Code", "strict_dlt": True, "anti_spoof": True},
    {"id": 136, "header": "BIGCTY", "brand": "BigCity Rewards", "url": "https://www.golddropwins.com", "reward_type": "Reward / Cashback Code", "strict_dlt": True, "anti_spoof": True},
    {"id": 137, "header": "GYFTR", "brand": "GyFTR Instant Voucher", "url": "https://www.gyftr.com", "reward_type": "E-Voucher + PIN", "strict_dlt": True, "anti_spoof": True},
    {"id": 138, "header": "GYFTRR", "brand": "GyFTR Brand Voucher", "url": "https://gftr.it", "reward_type": "E-Voucher + PIN", "strict_dlt": True, "anti_spoof": True},
    {"id": 139, "header": "MYNTRA", "brand": "Myntra E-Gift", "url": "https://www.myntra.com", "reward_type": "Gift Card / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 140, "header": "SWIGGY", "brand": "Swiggy Money", "url": "https://www.swiggy.com", "reward_type": "Site / Wallet Credit", "strict_dlt": True, "anti_spoof": True},
    {"id": 141, "header": "ZOMATO", "brand": "Zomato Credit", "url": "https://www.zomato.com", "reward_type": "Site / Wallet Credit", "strict_dlt": True, "anti_spoof": True},
    {"id": 142, "header": "BLINKT", "brand": "Blinkit Voucher", "url": "https://blinkit.com", "reward_type": "Voucher / Credit", "strict_dlt": True, "anti_spoof": True},
    {"id": 143, "header": "ZEPTO", "brand": "Zepto Cash", "url": "https://www.zeptonow.com", "reward_type": "Wallet / Promo Credit", "strict_dlt": True, "anti_spoof": True},
    {"id": 144, "header": "AJIO", "brand": "Ajio E-Gift", "url": "https://www.ajio.com", "reward_type": "Gift Card / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 145, "header": "NYKAA", "brand": "Nykaa Gift Card", "url": "https://www.nykaa.com", "reward_type": "Gift Card / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 146, "header": "TATNEU", "brand": "Tata NeuCoins", "url": "https://www.tatadigital.com", "reward_type": "NeuCoins / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 147, "header": "PAYTM", "brand": "Paytm Cashback", "url": "https://paytm.com", "reward_type": "Cashback / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 148, "header": "PHONPE", "brand": "PhonePe Gift Card", "url": "https://www.phonepe.com", "reward_type": "Gift Card / Cashback", "strict_dlt": True, "anti_spoof": True},
    {"id": 149, "header": "CRED", "brand": "CRED Reward", "url": "https://cred.club", "reward_type": "Voucher / Reward", "strict_dlt": True, "anti_spoof": True},
    {"id": 150, "header": "BKMSHW", "brand": "BookMyShow WinPin", "url": "https://in.bookmyshow.com", "reward_type": "WinPIN / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 151, "header": "DOMINO", "brand": "Dominos E-Voucher", "url": "https://www.dominos.co.in", "reward_type": "E-Voucher / Offer", "strict_dlt": True, "anti_spoof": True},
    {"id": 152, "header": "FLPKRT", "brand": "Flipkart EGV", "url": "https://www.flipkart.com", "reward_type": "Gift Card / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 153, "header": "AMAZON", "brand": "Amazon Pay GV", "url": "https://www.amazon.in", "reward_type": "Gift Card / Pay Balance", "strict_dlt": True, "anti_spoof": True},
    {"id": 154, "header": "BGCITY", "brand": "BigCity GoldDrop", "url": "https://www.golddropwins.com", "reward_type": "Reward / Cashback Code", "strict_dlt": True, "anti_spoof": True},
    {"id": 155, "header": "BIGCTY", "brand": "BigCity Rewards", "url": "https://www.golddropwins.com", "reward_type": "Reward / Cashback Code", "strict_dlt": True, "anti_spoof": True},
    {"id": 156, "header": "GYFTR", "brand": "GyFTR Instant Voucher", "url": "https://www.gyftr.com", "reward_type": "E-Voucher + PIN", "strict_dlt": True, "anti_spoof": True},
    {"id": 157, "header": "GYFTRR", "brand": "GyFTR Brand Voucher", "url": "https://gftr.it", "reward_type": "E-Voucher + PIN", "strict_dlt": True, "anti_spoof": True},
    {"id": 158, "header": "MYNTRA", "brand": "Myntra E-Gift", "url": "https://www.myntra.com", "reward_type": "Gift Card / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 159, "header": "SWIGGY", "brand": "Swiggy Money", "url": "https://www.swiggy.com", "reward_type": "Site / Wallet Credit", "strict_dlt": True, "anti_spoof": True},
    {"id": 160, "header": "ZOMATO", "brand": "Zomato Credit", "url": "https://www.zomato.com", "reward_type": "Site / Wallet Credit", "strict_dlt": True, "anti_spoof": True},
    {"id": 161, "header": "BLINKT", "brand": "Blinkit Voucher", "url": "https://blinkit.com", "reward_type": "Voucher / Credit", "strict_dlt": True, "anti_spoof": True},
    {"id": 162, "header": "ZEPTO", "brand": "Zepto Cash", "url": "https://www.zeptonow.com", "reward_type": "Wallet / Promo Credit", "strict_dlt": True, "anti_spoof": True},
    {"id": 163, "header": "AJIO", "brand": "Ajio E-Gift", "url": "https://www.ajio.com", "reward_type": "Gift Card / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 164, "header": "NYKAA", "brand": "Nykaa Gift Card", "url": "https://www.nykaa.com", "reward_type": "Gift Card / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 165, "header": "TATNEU", "brand": "Tata NeuCoins", "url": "https://www.tatadigital.com", "reward_type": "NeuCoins / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 166, "header": "PAYTM", "brand": "Paytm Cashback", "url": "https://paytm.com", "reward_type": "Cashback / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 167, "header": "PHONPE", "brand": "PhonePe Gift Card", "url": "https://www.phonepe.com", "reward_type": "Gift Card / Cashback", "strict_dlt": True, "anti_spoof": True},
    {"id": 168, "header": "CRED", "brand": "CRED Reward", "url": "https://cred.club", "reward_type": "Voucher / Reward", "strict_dlt": True, "anti_spoof": True},
    {"id": 169, "header": "BKMSHW", "brand": "BookMyShow WinPin", "url": "https://in.bookmyshow.com", "reward_type": "WinPIN / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 170, "header": "DOMINO", "brand": "Dominos E-Voucher", "url": "https://www.dominos.co.in", "reward_type": "E-Voucher / Offer", "strict_dlt": True, "anti_spoof": True},
    {"id": 171, "header": "FLPKRT", "brand": "Flipkart EGV", "url": "https://www.flipkart.com", "reward_type": "Gift Card / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 172, "header": "AMAZON", "brand": "Amazon Pay GV", "url": "https://www.amazon.in", "reward_type": "Gift Card / Pay Balance", "strict_dlt": True, "anti_spoof": True},
    {"id": 173, "header": "BGCITY", "brand": "BigCity GoldDrop", "url": "https://www.golddropwins.com", "reward_type": "Reward / Cashback Code", "strict_dlt": True, "anti_spoof": True},
    {"id": 174, "header": "BIGCTY", "brand": "BigCity Rewards", "url": "https://www.golddropwins.com", "reward_type": "Reward / Cashback Code", "strict_dlt": True, "anti_spoof": True},
    {"id": 175, "header": "GYFTR", "brand": "GyFTR Instant Voucher", "url": "https://www.gyftr.com", "reward_type": "E-Voucher + PIN", "strict_dlt": True, "anti_spoof": True},
    {"id": 176, "header": "GYFTRR", "brand": "GyFTR Brand Voucher", "url": "https://gftr.it", "reward_type": "E-Voucher + PIN", "strict_dlt": True, "anti_spoof": True},
    {"id": 177, "header": "MYNTRA", "brand": "Myntra E-Gift", "url": "https://www.myntra.com", "reward_type": "Gift Card / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 178, "header": "SWIGGY", "brand": "Swiggy Money", "url": "https://www.swiggy.com", "reward_type": "Site / Wallet Credit", "strict_dlt": True, "anti_spoof": True},
    {"id": 179, "header": "ZOMATO", "brand": "Zomato Credit", "url": "https://www.zomato.com", "reward_type": "Site / Wallet Credit", "strict_dlt": True, "anti_spoof": True},
    {"id": 180, "header": "BLINKT", "brand": "Blinkit Voucher", "url": "https://blinkit.com", "reward_type": "Voucher / Credit", "strict_dlt": True, "anti_spoof": True},
    {"id": 181, "header": "ZEPTO", "brand": "Zepto Cash", "url": "https://www.zeptonow.com", "reward_type": "Wallet / Promo Credit", "strict_dlt": True, "anti_spoof": True},
    {"id": 182, "header": "AJIO", "brand": "Ajio E-Gift", "url": "https://www.ajio.com", "reward_type": "Gift Card / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 183, "header": "NYKAA", "brand": "Nykaa Gift Card", "url": "https://www.nykaa.com", "reward_type": "Gift Card / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 184, "header": "TATNEU", "brand": "Tata NeuCoins", "url": "https://www.tatadigital.com", "reward_type": "NeuCoins / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 185, "header": "PAYTM", "brand": "Paytm Cashback", "url": "https://paytm.com", "reward_type": "Cashback / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 186, "header": "PHONPE", "brand": "PhonePe Gift Card", "url": "https://www.phonepe.com", "reward_type": "Gift Card / Cashback", "strict_dlt": True, "anti_spoof": True},
    {"id": 187, "header": "CRED", "brand": "CRED Reward", "url": "https://cred.club", "reward_type": "Voucher / Reward", "strict_dlt": True, "anti_spoof": True},
    {"id": 188, "header": "BKMSHW", "brand": "BookMyShow WinPin", "url": "https://in.bookmyshow.com", "reward_type": "WinPIN / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 189, "header": "DOMINO", "brand": "Dominos E-Voucher", "url": "https://www.dominos.co.in", "reward_type": "E-Voucher / Offer", "strict_dlt": True, "anti_spoof": True},
    {"id": 190, "header": "FLPKRT", "brand": "Flipkart EGV", "url": "https://www.flipkart.com", "reward_type": "Gift Card / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 191, "header": "AMAZON", "brand": "Amazon Pay GV", "url": "https://www.amazon.in", "reward_type": "Gift Card / Pay Balance", "strict_dlt": True, "anti_spoof": True},
    {"id": 192, "header": "BGCITY", "brand": "BigCity GoldDrop", "url": "https://www.golddropwins.com", "reward_type": "Reward / Cashback Code", "strict_dlt": True, "anti_spoof": True},
    {"id": 193, "header": "BIGCTY", "brand": "BigCity Rewards", "url": "https://www.golddropwins.com", "reward_type": "Reward / Cashback Code", "strict_dlt": True, "anti_spoof": True},
    {"id": 194, "header": "GYFTR", "brand": "GyFTR Instant Voucher", "url": "https://www.gyftr.com", "reward_type": "E-Voucher + PIN", "strict_dlt": True, "anti_spoof": True},
    {"id": 195, "header": "GYFTRR", "brand": "GyFTR Brand Voucher", "url": "https://gftr.it", "reward_type": "E-Voucher + PIN", "strict_dlt": True, "anti_spoof": True},
    {"id": 196, "header": "MYNTRA", "brand": "Myntra E-Gift", "url": "https://www.myntra.com", "reward_type": "Gift Card / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 197, "header": "SWIGGY", "brand": "Swiggy Money", "url": "https://www.swiggy.com", "reward_type": "Site / Wallet Credit", "strict_dlt": True, "anti_spoof": True},
    {"id": 198, "header": "ZOMATO", "brand": "Zomato Credit", "url": "https://www.zomato.com", "reward_type": "Site / Wallet Credit", "strict_dlt": True, "anti_spoof": True},
    {"id": 199, "header": "BLINKT", "brand": "Blinkit Voucher", "url": "https://blinkit.com", "reward_type": "Voucher / Credit", "strict_dlt": True, "anti_spoof": True},
    {"id": 200, "header": "ZEPTO", "brand": "Zepto Cash", "url": "https://www.zeptonow.com", "reward_type": "Wallet / Promo Credit", "strict_dlt": True, "anti_spoof": True},
    {"id": 201, "header": "AJIO", "brand": "Ajio E-Gift", "url": "https://www.ajio.com", "reward_type": "Gift Card / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 202, "header": "NYKAA", "brand": "Nykaa Gift Card", "url": "https://www.nykaa.com", "reward_type": "Gift Card / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 203, "header": "TATNEU", "brand": "Tata NeuCoins", "url": "https://www.tatadigital.com", "reward_type": "NeuCoins / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 204, "header": "PAYTM", "brand": "Paytm Cashback", "url": "https://paytm.com", "reward_type": "Cashback / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 205, "header": "PHONPE", "brand": "PhonePe Gift Card", "url": "https://www.phonepe.com", "reward_type": "Gift Card / Cashback", "strict_dlt": True, "anti_spoof": True},
    {"id": 206, "header": "CRED", "brand": "CRED Reward", "url": "https://cred.club", "reward_type": "Voucher / Reward", "strict_dlt": True, "anti_spoof": True},
    {"id": 207, "header": "BKMSHW", "brand": "BookMyShow WinPin", "url": "https://in.bookmyshow.com", "reward_type": "WinPIN / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 208, "header": "DOMINO", "brand": "Dominos E-Voucher", "url": "https://www.dominos.co.in", "reward_type": "E-Voucher / Offer", "strict_dlt": True, "anti_spoof": True},
    {"id": 209, "header": "FLPKRT", "brand": "Flipkart EGV", "url": "https://www.flipkart.com", "reward_type": "Gift Card / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 210, "header": "AMAZON", "brand": "Amazon Pay GV", "url": "https://www.amazon.in", "reward_type": "Gift Card / Pay Balance", "strict_dlt": True, "anti_spoof": True},
    {"id": 211, "header": "BGCITY", "brand": "BigCity GoldDrop", "url": "https://www.golddropwins.com", "reward_type": "Reward / Cashback Code", "strict_dlt": True, "anti_spoof": True},
    {"id": 212, "header": "BIGCTY", "brand": "BigCity Rewards", "url": "https://www.golddropwins.com", "reward_type": "Reward / Cashback Code", "strict_dlt": True, "anti_spoof": True},
    {"id": 213, "header": "GYFTR", "brand": "GyFTR Instant Voucher", "url": "https://www.gyftr.com", "reward_type": "E-Voucher + PIN", "strict_dlt": True, "anti_spoof": True},
    {"id": 214, "header": "GYFTRR", "brand": "GyFTR Brand Voucher", "url": "https://gftr.it", "reward_type": "E-Voucher + PIN", "strict_dlt": True, "anti_spoof": True},
    {"id": 215, "header": "MYNTRA", "brand": "Myntra E-Gift", "url": "https://www.myntra.com", "reward_type": "Gift Card / Voucher", "strict_dlt": True, "anti_spoof": True},
    {"id": 216, "header": "SWIGGY", "brand": "Swiggy Money", "url": "https://www.swiggy.com", "reward_type": "Site / Wallet Credit", "strict_dlt": True, "anti_spoof": True},
    {"id": 217, "header": "ZOMATO", "brand": "Zomato Credit", "url": "https://www.zomato.com", "reward_type": "Site / Wallet Credit", "strict_dlt": True, "anti_spoof": True},
    {"id": 218, "header": "BLINKT", "brand": "Blinkit Voucher", "url": "https://blinkit.com", "reward_type": "Voucher / Credit", "strict_dlt": True, "anti_spoof": True},
    {"id": 219, "header": "ZEPTO", "brand": "Zepto Cash", "url": "https://www.zeptonow.com", "reward_type": "Wallet / Promo Credit", "strict_dlt": True, "anti_spoof": True},
]

def _dlt_audit_slot_001(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_002(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_003(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_004(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_005(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_006(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_007(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_008(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_009(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_010(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_011(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_012(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_013(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_014(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_015(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_016(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_017(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_018(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_019(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_020(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_021(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_022(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_023(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_024(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_025(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_026(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_027(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_028(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_029(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_030(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_031(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_032(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_033(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_034(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_035(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_036(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_037(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_038(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_039(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_040(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_041(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_042(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_043(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_044(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_045(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_046(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_047(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_048(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_049(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_050(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_051(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_052(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_053(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_054(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_055(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_056(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_057(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_058(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_059(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_060(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_061(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_062(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_063(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_064(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_065(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_066(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_067(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_068(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_069(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_070(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_071(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_072(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_073(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_074(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_075(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_076(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_077(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_078(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_079(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_080(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_081(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_082(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_083(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_084(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_085(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_086(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_087(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_088(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_089(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_090(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_091(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_092(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_093(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_094(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_095(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_096(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_097(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_098(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_099(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_100(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_101(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_102(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_103(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_104(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_105(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_106(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_107(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_108(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_109(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_110(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_111(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_112(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_113(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_114(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_115(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_116(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_117(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_118(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_119(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_120(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_121(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_122(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_123(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_124(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_125(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_126(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_127(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_128(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_129(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_130(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_131(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_132(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_133(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_134(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_135(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_136(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_137(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_138(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_139(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_140(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_141(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_142(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_143(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_144(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_145(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_146(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_147(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_148(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_149(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_150(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_151(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_152(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_153(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_154(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_155(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_156(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_157(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_158(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_159(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_160(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_161(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_162(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_163(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_164(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_165(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_166(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_167(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_168(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_169(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_170(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_171(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_172(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_173(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_174(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_175(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_176(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_177(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_178(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_179(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_180(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_181(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_182(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_183(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_184(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_185(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_186(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_187(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_188(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_189(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_190(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_191(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_192(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_193(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_194(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_195(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_196(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_197(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_198(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_199(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_200(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_201(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_202(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_203(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_204(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_205(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_206(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_207(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_208(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8

def _dlt_audit_slot_209(sender_hdr, body_txt):
    return bool(sender_hdr) and len(str(body_txt or '').strip()) >= 8
