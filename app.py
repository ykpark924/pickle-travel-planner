"""여행 계획 및 비용 계산 — backend.

여행(여행 목록) · 팀별 항공편 · 날짜별 일정 · 비용 정산 · 메모 · 저장 위치(지도)를 한 곳에 담는다.
SQLite 한 파일(DATA_DIR)에 여행 문서를 통째로 JSON 으로 저장하고, 모든 변경은
BEGIN IMMEDIATE 안에서 읽고-고쳐-쓰기 때문에 여러 사람이 동시에 눌러도 잃어버리지 않는다.

저장 위치(places)는 따로 표를 두고, 여행 문서와 같은 응답(api/load)에 함께 실어 보낸다.
하단 개발자 앱 목록은 dev_app_list.py(공용 모듈)를 기본값으로 쓰고, 만든 사람이 앱 안에서
바꾼 값은 kv 에 남겨 그 미니앱만 다르게 쓴다.
"""

import base64
import datetime
import io
import json
import os
import random
import re
import sqlite3
import time
import uuid
import zipfile
import zlib
from pathlib import Path

from flask import Flask, Response, jsonify, request

app = Flask(__name__)

DATA_DIR = os.environ.get("DATA_DIR") or os.path.join(
    os.path.dirname(os.path.abspath(__file__)), "_data"
)
DB_PATH = os.path.join(DATA_DIR, "travel.db")
VERSION = "2026.12.15-r14"

# 하단 개발자 앱 목록의 기본값 — 공용 모듈(mini-apps/_shared/dev_app_list.json → dev_app_list.py).
# 이 줄은 자체 빌드(.zip)를 만들 때 그때의 설정값으로 바뀌어 들어간다.
try:
    from dev_app_list import DEFAULT_DEV_APPS as _DEV_MODULE_APPS
except Exception:  # noqa: BLE001  (모듈이 아직 배포되지 않은 폴더에서도 그대로 돈다)
    _DEV_MODULE_APPS = [
        {"id": "game-yongho-yuhui", "label": "🎮 용호유희",
         "url": "https://the-way-of-big-fury-prototype.driedgoat8.chatgpt.site/",
         "kind": "game", "order": 1},
        {"id": "mini-app-messenger", "label": "💬 전용 메신저",
         "url": "pickle://mini-app?id=fa4b343f-bd39-4d6a-9f53-b5af814faa72",
         "kind": "mini-app", "order": 2},
        {"id": "mini-app-travel-planner", "label": "✈️ 여행 계획 및 비용",
         "url": "pickle://mini-app?id=cb5ad903-4dd3-49af-a761-adb469ee206b",
         "kind": "mini-app", "order": 3},
    ]

DEV_APPS = [dict(x) for x in _DEV_MODULE_APPS]
DEFAULT_DEV_APPS = [dict(x) for x in DEV_APPS]  # @dev-apps
DEV_APPS_KEY = "dev_apps_json"
DEV_APPS_MAX = 6
DEV_LABEL_MAX = 40
DEV_URL_MAX = 300
DEV_KINDS = ("game", "mini-app", "web")
DEV_URL_RE = re.compile(r"^(https://[^\s<>\"']+|pickle://mini-app\?id=[0-9a-fA-F-]{8,64})$")

MAX_TRIP_BYTES = 140_000
MAX_ENTRIES = 500

DATE_RE = re.compile(r"^\d{4}-\d{2}-\d{2}$")
TIME_RE = re.compile(r"^\d{2}:\d{2}$")

FIELDS = {
    "flight": {
        "team": 4, "dir": 4, "date": 10, "dep": 5, "arr": 5,
        "from": 24, "to": 24, "carrier": 20, "no": 12, "cls": 12,
        "dur": 14, "booking": 40, "memo": 60,
        "cur": 3, "payer": 4, "scope": 4, "expense_id": 20,
    },
    "stay": {
        "hotel": 60, "check_in": 10, "check_out": 10,
        "cur": 3, "payer": 4, "scope": 4, "memo": 60, "expense_id": 20, "place_id": 40,
        # 확정한 숙소 후보를 가리킨다 (후보 → 확정을 다시 눌러도 같은 줄을 고친다)
        "candidate_id": 40,
    },
    "plan": {
        "date": 10, "time": 5, "place": 60, "team": 4, "memo": 80, "place_id": 40,
    },
    "expense": {
        "date": 10, "title": 50, "cur": 3, "payer": 4, "scope": 4, "memo": 40, "cat": 16,
    },
    "transfer": {
        "team": 4, "leg": 6, "route": 40, "mode": 6, "cur": 3,
        "scope": 4, "note": 40, "date": 10, "expense_id": 20,
        # 공항 이동 계산기(자차)가 남기는 값 — 주차장·차량 할인·입출차 시각·주차비·통행료
        "airport": 8, "park_kind": 6, "vehicle": 10, "in_at": 16, "out_at": 16,
    },
    "memo": {"text": 600},
}

TEAM_VALUES = {"A", "B", "ALL"}
PAYER_VALUES = {"A", "B"}
SCOPE_VALUES = {"A", "B", "ALL"}
CUR_VALUES = {"KRW", "JPY"}
DIR_VALUES = {"out", "ret"}
LEG_VALUES = {"home", "local"}
MODE_VALUES = {"bus", "rail", "taxi", "car"}
# 비용 분류 — r9 에서 '교통(transport)'을 '공항 이동'과 '여행지 교통비'로 나눴다.
# 'transport' 는 예전 기록을 읽기 위해 남겨 둔다 (마이그레이션이 두 분류로 옮긴다).
CAT_VALUES = {
    "flight", "lodging", "airport_transfer", "local_transport", "food", "other", "transport",
}
LEGACY_CAT_SPLIT = ("airport_transfer", "local_transport")
# 이름·내용에 이 말이 있으면 공항 이동, 없으면 여행지 교통비 (기획안이 정한 규칙)
AIRPORT_WORDS = ("공항", "리무진", "공항버스", "주차", "톨게이트", "통행료", "airport")

# 인천공항 주차 요금 (2026년 기준 안내 값)
AIRPORT_PARKING = {
    "long": {"hour_fee": 1000, "day_max": 9000},
    "short": {"base_min": 30, "base_fee": 1200, "step_min": 15, "step_fee": 600,
              "day_max": 24000},
}
AIRPORT_NAMES = {"ICN_T1": "인천공항 T1", "ICN_T2": "인천공항 T2"}
VEHICLE_DISCOUNT = {"normal": 0, "eco12": 50, "multi": 50, "eco3": 20}
VEHICLE_LABEL = {
    "normal": "일반", "eco12": "전기차·저공해 1·2종",
    "multi": "다자녀", "eco3": "저공해 3종",
}

# 저장 위치(지도) — 여행 문서와 따로 두는 표
PLACE_CATEGORIES = {"숙소", "공항", "관광", "식당", "집합", "기타"}
PLACES_PER_TRIP_MAX = 150
# 새로 설치한 앱에 처음 한 번 들어가는 '견본 여행'. 실제 여행이 아니라 가상의 예시다.
# (r14) 예전에는 만든 사람의 진짜 여행이 견본으로 심겨서, 남이 설치만 해도 남의 일정·
# 예약번호·집 주소가 그대로 보였다. 견본은 이제 이름부터 '[예시]'인 가상의 여행이다.
SEED_TRIP_ID = "trip-sample-osaka"
SAMPLE_TRIP_TITLE = "[예시] 오사카 · 교토 3박 4일"
SAMPLE_ORIGIN = "서울역"
SAMPLE_NOTE = "예시 여행입니다. 수정하거나 삭제하고 새 여행을 만들어 보세요."

# 숙소 후보(비교) — 여행 문서·위치와 따로 두는 표
LODGING_STATUS = ("후보", "유력", "확정", "탈락")
LODGING_PER_TRIP_MAX = 60

# 공유(r10) — 여행 하나하나가 누구 것이고, 누구에게 보여 줄지.
#   주인(owner_id)만 공유를 켜고 끄며 6자리 코드를 발급한다.
#   코드로 들어온 동행자는 방장 승인(approved) 뒤에야 그 여행 하나만 본다.
OWNER_KEY = "owner_uid"
VISIBILITY_VALUES = ("private", "shared")
MEMBER_STATUS = ("approved", "pending", "rejected")
MEMBER_MAX = 40
SHARE_CODE_RE = re.compile(r"^\d{6}$")
SHARE_CODE_TRIES = 60
# 여행 표에 더하는 열 (예전 표에도 그대로 더해진다 — 저장된 자료는 건드리지 않는다)
TRIP_COLUMNS_ADD = (
    ("owner_id", "TEXT DEFAULT ''"),
    ("visibility", "TEXT DEFAULT 'private'"),
    ("share_code", "TEXT DEFAULT ''"),
    ("shared_at", "REAL DEFAULT NULL"),
    # 보기 전용 링크(주소를 아는 사람 누구나)에도 보여 줄지 — 기본은 아니다(0)
    ("link_public", "INTEGER DEFAULT 0"),
)

# 해외여행 준비(유심·보험) — 여행 문서 안 prep 에 담는다 (표를 따로 두지 않는다)
PREP_KEYS = ("usim", "insurance")
PREP_STATUS = ("todo", "done")
PREP_LABELS = {"usim": "유심/eSIM", "insurance": "여행자 보험"}
PREP_PROVIDER_MAX = 40
PREP_MEMO_MAX = 120
PREP_COST_MAX = 10_000_000

# --------------------------------------------------------------------------- db

def connect():
    os.makedirs(DATA_DIR, exist_ok=True)
    conn = sqlite3.connect(DB_PATH, timeout=8, isolation_level=None)
    conn.execute("PRAGMA busy_timeout=8000")
    conn.execute("PRAGMA journal_mode=WAL")
    conn.execute(
        "CREATE TABLE IF NOT EXISTS trips("
        "id TEXT PRIMARY KEY, doc TEXT NOT NULL, updated_at REAL NOT NULL)"
    )
    conn.execute("CREATE TABLE IF NOT EXISTS kv(k TEXT PRIMARY KEY, v TEXT NOT NULL)")
    conn.execute(
        "CREATE TABLE IF NOT EXISTS places("
        "id TEXT PRIMARY KEY, trip_id TEXT NOT NULL, name TEXT NOT NULL, category TEXT NOT NULL,"
        "address TEXT, lat REAL, lng REAL, maps_url TEXT, memo TEXT, day_label TEXT,"
        "created_at REAL NOT NULL, updated_at REAL NOT NULL)"
    )
    conn.execute("CREATE INDEX IF NOT EXISTS idx_places_trip ON places(trip_id)")
    conn.execute(
        "CREATE TABLE IF NOT EXISTS lodging_candidates("
        "id TEXT PRIMARY KEY, trip_id TEXT NOT NULL, name TEXT NOT NULL, booking_url TEXT,"
        "location TEXT, place_id TEXT, lat REAL, lng REAL, maps_url TEXT, price REAL,"
        "currency TEXT, checkin TEXT, checkout TEXT, nights INTEGER, status TEXT, memo TEXT,"
        "image_data TEXT, image_name TEXT, deleted_at INTEGER DEFAULT NULL,"
        "created_at REAL NOT NULL, updated_at REAL NOT NULL)"
    )
    # 예전에 만들어진 표에도 캡처·삭제(soft delete) 열을 더해 둔다 (지워지는 자료 없다)
    cols = {row[1] for row in conn.execute("PRAGMA table_info(lodging_candidates)").fetchall()}
    for name in ("image_data", "image_name"):
        if name not in cols:
            conn.execute("ALTER TABLE lodging_candidates ADD COLUMN %s TEXT" % name)
    if "deleted_at" not in cols:
        conn.execute(
            "ALTER TABLE lodging_candidates ADD COLUMN deleted_at INTEGER DEFAULT NULL"
        )
    conn.execute(
        "CREATE INDEX IF NOT EXISTS idx_lodging_trip ON lodging_candidates(trip_id)"
    )
    # 사람마다 다른 값(공항 이동 출발지 등) — user_id 별로 따로 남긴다
    conn.execute(
        "CREATE TABLE IF NOT EXISTS user_prefs("
        "user_id TEXT PRIMARY KEY, prefs TEXT NOT NULL, updated_at REAL NOT NULL)"
    )
    # 여행마다 주인·공개 범위·공유 코드 (r10). 예전에 만든 표에는 열을 더한다.
    cols = {row[1] for row in conn.execute("PRAGMA table_info(trips)").fetchall()}
    for name, ddl in TRIP_COLUMNS_ADD:
        if name not in cols:
            conn.execute("ALTER TABLE trips ADD COLUMN %s %s" % (name, ddl))
    # 동행자 명단 — 코드로 들어온 사람은 pending, 방장이 승인해야 approved.
    conn.execute(
        "CREATE TABLE IF NOT EXISTS trip_members("
        "id TEXT PRIMARY KEY, trip_id TEXT NOT NULL, user_id TEXT DEFAULT '',"
        " handle TEXT DEFAULT '', display_name TEXT DEFAULT '', status TEXT DEFAULT 'pending',"
        " via TEXT DEFAULT 'code', code TEXT DEFAULT '',"
        " created_at REAL NOT NULL, updated_at REAL NOT NULL)"
    )
    conn.execute("CREATE INDEX IF NOT EXISTS idx_members_trip ON trip_members(trip_id)")
    conn.execute("CREATE INDEX IF NOT EXISTS idx_members_user ON trip_members(user_id)")
    # 사람 수 (방장만 본다). 정상 호출(owner·member)마다 사람별 한 줄씩 남긴다.
    conn.execute(
        "CREATE TABLE IF NOT EXISTS app_visitors("
        "user_id TEXT PRIMARY KEY, name TEXT NOT NULL DEFAULT '', role TEXT NOT NULL DEFAULT '',"
        " first_seen REAL NOT NULL DEFAULT 0, last_seen REAL NOT NULL DEFAULT 0)"
    )
    return conn

def current_rev(conn):
    row = conn.execute("SELECT v FROM kv WHERE k='rev'").fetchone()
    try:
        return int(row[0]) if row else 0
    except (TypeError, ValueError):
        return 0

def bump_rev(conn):
    conn.execute(
        "INSERT INTO kv(k,v) VALUES('rev','1') "
        "ON CONFLICT(k) DO UPDATE SET v=CAST(CAST(v AS INTEGER)+1 AS TEXT)"
    )

def trip_order(doc):
    return (doc.get("start_date") or "9999-99-99", doc.get("created_at") or 0, doc.get("title") or "")

# --------------------------------------------------- 사람과 권한 (r10)
# 여행은 하나하나 주인이 있고(owner_id), 기본은 '🔒 나만 보기'(private)다.
# 공유(shared)로 바꾸면 6자리 코드가 생기고, 코드로 온 동행자는 방장 승인 뒤에야 본다.

def owner_uid_of(conn):
    """이 미니앱을 만든 사람의 신원(처음 owner 로 들어온 X-User)."""
    row = conn.execute("SELECT v FROM kv WHERE k=?", (OWNER_KEY,)).fetchone()
    return clean_text(row[0], 80) if row and row[0] else ""

def caller_handle():
    """앱이 사람 이름·핸들을 헤더로 보내면 그 값을 초대 대조에 쓴다.

    신원은 오직 앱이 붙여 주는 X-User 계열 헤더에서만 온다. 예전에는 주소 뒤
    `?handle=` / `?name=` 도 이름으로 받아 줬는데, 그 길로 다른 사람이 방장이 이름으로
    걸어 둔 연락처 초대를 가로챈 뒤 그 여행을 계속 볼 수 있었다. 그 길은 닫았다.
    """
    for key in ("X-User-Handle", "X-User-Name"):
        value = clean_text(request.headers.get(key), 60)
        if value:
            return value
    return ""

def save(conn):
    """이 요청이 DB에 쓴 것을 지금 확정한다 (r11).

    연결은 isolation_level=None 이라 보통은 execute 즉시 반영되지만, 앞선 코드가 연
    트랜잭션(BEGIN IMMEDIATE)이 남아 있으면 이 호출 없이는 응답을 보낸 뒤 사라진다.
    그래서 정말로 남겨야 하는 자리(주인 귀속·초대 연결)에서는 한 번 더 확정한다.
    다른 곳이 연 트랜잭션 안이면(커밋·롤백은 그쪽 몫) 손대지 않고 False 를 준다.
    """
    if conn.in_transaction:
        return False
    conn.commit()
    return True

def identity(conn):
    """지금 요청을 보낸 사람. 신원이 없는 호출(앱이 스스로 부르는 api/load 등)은 '보기 전용'과 같다.

    주인 귀속(owner_id)은 여기서 DB를 고치므로, 고친 것이 있으면 save() 로 바로 확정한다.
    확정하지 않으면 주인이 자기 여행을 못 보고 사라진 것처럼 보인다.
    """
    uid = clean_text(request.headers.get("X-User"), 80)
    role = caller_role()
    ident = {"uid": uid, "role": role, "handle": caller_handle(), "name": "", "owner": False}
    changed = False
    if uid and role == "owner":
        current = owner_uid_of(conn)
        if current and current != uid:
            # 만든 사람의 신원이 바뀌면(앱을 다시 깐 경우 등) 그 사람 여행을 새 신원으로 이어 준다
            conn.execute("UPDATE trips SET owner_id=? WHERE owner_id=?", (uid, current))
            changed = True
        if current != uid:
            conn.execute("INSERT OR REPLACE INTO kv(k,v) VALUES(?,?)", (OWNER_KEY, uid))
            changed = True
        # 주인 없이 저장된 예전 여행은 만든 사람 것으로 귀속한다 (자료 손실 0).
        # 귀속할 행이 남아 있을 때만 UPDATE — 요청마다 쓰기 잠금을 잡지 않게 한다.
        pending = conn.execute(
            "SELECT id FROM trips WHERE owner_id IS NULL OR owner_id='' LIMIT 1"
        ).fetchone()
        if pending:
            conn.execute("UPDATE trips SET owner_id=? WHERE owner_id IS NULL OR owner_id=''", (uid,))
            changed = True
        ident["owner"] = True
    elif uid and owner_uid_of(conn) == uid:
        ident["owner"] = True
    if changed:
        save(conn)
    return ident

def trip_row(conn, trip_id):
    return conn.execute(
        "SELECT id, owner_id, visibility, share_code, link_public FROM trips WHERE id=?",
        (trip_id,),
    ).fetchone()

def member_row(conn, trip_id, uid):
    if not uid:
        return None
    return conn.execute(
        "SELECT id, status FROM trip_members WHERE trip_id=? AND user_id=?"
        " ORDER BY CASE status WHEN 'approved' THEN 0 WHEN 'pending' THEN 1 ELSE 2 END LIMIT 1",
        (trip_id, uid),
    ).fetchone()

def is_member(conn, trip_id, uid):
    row = member_row(conn, trip_id, uid)
    return bool(row and row[1] == "approved")

def accessible_trip_ids(conn, ident):
    """이 사람이 볼 수 있는 여행 id 만. 남의 비공개·미승인 여행은 여기서 끊긴다."""
    uid = ident.get("uid") or ""
    out = set()
    for trip_id, owner_id, visibility, link_public in conn.execute(
        "SELECT id, owner_id, visibility, link_public FROM trips"
    ).fetchall():
        if uid and (owner_id or "") == uid:
            out.add(trip_id)
            continue
        if (visibility or "private") != "shared":
            continue
        if not uid:
            # 보기 전용(링크·신원 없음) — 방장이 '링크에도 공개'를 켜 둔 공유 여행만
            if link_public:
                out.add(trip_id)
            continue
        if is_member(conn, trip_id, uid):
            out.add(trip_id)
    return out

def handle_key(value):
    """초대 대조용 이름 — @·대소문자 차이 정도는 같은 사람으로 본다."""
    text = clean_text(value, 60).lower()
    if not text:
        return ""
    return text[1:] if text.startswith("@") else text

def bind_invites(conn, ident):
    """연락처로 미리 승인해 둔 초대(핸들·이름)에 지금 사람을 이어 준다."""
    uid = ident.get("uid") or ""
    keys = {handle_key(ident.get("handle"))}
    keys.discard("")
    if not uid or not keys:
        return 0
    rows = conn.execute(
        "SELECT id, handle, display_name FROM trip_members"
        " WHERE status='approved' AND (user_id IS NULL OR user_id='')"
    ).fetchall()
    now, hit = time.time(), 0
    for member_id, handle, name in rows:
        if handle_key(handle) in keys or handle_key(name) in keys:
            conn.execute(
                "UPDATE trip_members SET user_id=?, updated_at=? WHERE id=?",
                (uid, now, member_id),
            )
            hit += 1
    return hit

def member_list(conn, trip_id):
    """그 여행의 동행 명단 (방장 화면용). 대기 → 승인 → 거절 순."""
    rows = conn.execute(
        "SELECT id, user_id, handle, display_name, status, via, code, created_at, updated_at"
        " FROM trip_members WHERE trip_id=?"
        " ORDER BY CASE status WHEN 'pending' THEN 0 WHEN 'approved' THEN 1 ELSE 2 END,"
        " created_at",
        (trip_id,),
    ).fetchall()
    out = []
    for (mid, uid, handle, name, status, via, code, created, updated) in rows:
        out.append({
            "id": mid, "user_id": uid or "", "handle": handle or "",
            "display_name": name or "", "status": status or "pending",
            "via": via or "code", "code": code or "",
            "created_at": created, "updated_at": updated,
        })
    return out

def trip_share_out(conn, trip_id, owner_id, visibility, share_code, ident, link_public=0):
    """여행 하나에 붙는 공유 정보. 코드·동행 명단은 그 여행의 주인에게만 준다."""
    mine = bool(ident.get("uid")) and (owner_id or "") == ident["uid"]
    approved = conn.execute(
        "SELECT COUNT(*) FROM trip_members WHERE trip_id=? AND status='approved'",
        (trip_id,),
    ).fetchone()
    pending = conn.execute(
        "SELECT COUNT(*) FROM trip_members WHERE trip_id=? AND status='pending'",
        (trip_id,),
    ).fetchone()
    out = {
        "owner_id": owner_id or "",
        "visibility": "shared" if (visibility or "private") == "shared" else "private",
        "link_public": bool(link_public) if mine else False,
        "is_owner": mine,
        "share_code": (share_code or "") if mine else "",
        "member_count": approved[0] if approved else 0,
        "pending_count": (pending[0] if pending else 0) if mine else 0,
        "members": member_list(conn, trip_id) if mine else [],
        "my_member_status": "",
    }
    if not mine and ident.get("uid"):
        row = member_row(conn, trip_id, ident["uid"])
        out["my_member_status"] = row[1] if row else ""
    return out

def join_requests(conn, ident):
    """내가 코드를 넣어 둔 여행 중 아직 승인 전인 것 — 본문은 한 글자도 싣지 않는다."""
    if not ident.get("uid"):
        return []
    rows = conn.execute(
        "SELECT m.trip_id, m.code, m.status, m.created_at, m.updated_at, t.doc, t.visibility"
        " FROM trip_members m JOIN trips t ON t.id=m.trip_id"
        " WHERE m.user_id=? AND m.status IN ('pending','rejected')"
        " ORDER BY m.created_at",
        (ident["uid"],),
    ).fetchall()
    out = []
    for trip_id, code, status, created, updated, blob, visibility in rows:
        title = ""
        if (visibility or "private") == "shared":
            try:
                title = clean_text(json.loads(blob).get("title"), 60)
            except (TypeError, ValueError):
                title = ""
        out.append({
            "trip_id": trip_id, "trip_title": title, "code": code or "",
            "status": status, "requested_at": created, "updated_at": updated,
        })
    return out

def guard_write(conn, trip_id, ident):
    """그 여행을 고칠 수 있는가. (ok, 답할 응답) — 못 하면 응답을 그대로 돌려준다."""
    if not ident.get("uid"):
        return False, (jsonify(ok=False, message="보기 전용이라 저장할 수 없어요."), 403)
    row = trip_row(conn, trip_id)
    if not row:
        return False, (jsonify(ok=False, message="여행을 찾지 못했어요."), 404)
    if (row[1] or "") == ident["uid"]:
        return True, None
    if (row[2] or "private") == "shared" and is_member(conn, trip_id, ident["uid"]):
        return True, None
    return False, (jsonify(ok=False, message="이 여행을 고칠 권한이 없어요."), 403)

def guard_read(conn, trip_id, ident):
    """그 여행을 볼 수 있는가 (읽기 전용 길에서 쓴다)."""
    if not trip_id:
        return True, None
    if trip_id in accessible_trip_ids(conn, ident):
        return True, None
    if not ident.get("uid"):
        return False, (jsonify(ok=False, message="보기 전용이라 이 여행은 볼 수 없어요."), 403)
    return False, (jsonify(ok=False, message="이 여행을 볼 권한이 없어요."), 403)

# ------------------------------------------------------------ 저장 위치(지도)

PLACE_COLUMNS = (
    "id", "trip_id", "name", "category", "address", "lat", "lng",
    "maps_url", "memo", "day_label", "created_at", "updated_at",
)

def place_dict(row):
    out = dict(zip(PLACE_COLUMNS, row))
    out["lat"] = None if out.get("lat") is None else round(float(out["lat"]), 7)
    out["lng"] = None if out.get("lng") is None else round(float(out["lng"]), 7)
    return out

def places_all(conn, trip_id=""):
    """저장 위치 목록. trip_id 를 주면 그 여행의 것만."""
    sql = "SELECT " + ",".join(PLACE_COLUMNS) + " FROM places"
    args = ()
    if trip_id:
        sql += " WHERE trip_id=?"
        args = (trip_id,)
    sql += " ORDER BY created_at, name"
    return [place_dict(row) for row in conn.execute(sql, args).fetchall()]

def google_maps_url(lat, lng):
    """좌표로 만드는 구글 지도 링크 (좌표는 maps 조회 결과에서만 넣는다)."""
    if lat is None or lng is None:
        return ""
    return "https://www.google.com/maps?q=%.6f,%.6f" % (float(lat), float(lng))

COORD_PAIR_RE = re.compile(r"(-?\d{1,3}(?:\.\d+)?)\s*,\s*(-?\d{1,3}(?:\.\d+)?)")
COORD_3D_RE = re.compile(r"!3d(-?\d{1,3}(?:\.\d+)?)!4d(-?\d{1,3}(?:\.\d+)?)")

def _valid_point(lat, lng):
    try:
        lat = float(lat)
        lng = float(lng)
    except (TypeError, ValueError):
        return None
    if lat != lat or lng != lng:
        return None
    if not (-90.0 <= lat <= 90.0) or not (-180.0 <= lng <= 180.0):
        return None
    return lat, lng

def parse_coords(text):
    """구글 지도 링크나 '위도, 경도' 글에서 좌표를 읽는다. 없으면 (None, None).

    받아 주는 모양:
      https://www.google.com/maps/place/…/@33.8868,130.8825,17z…
      …?q=33.8868,130.8825   …&ll=33.8868,130.8825   …!3d33.8868!4d130.8825
      33.8868, 130.8825
    """
    raw = str(text or "")
    if not raw.strip():
        return None, None
    m = COORD_3D_RE.search(raw)
    if m:
        point = _valid_point(m.group(1), m.group(2))
        if point:
            return point
    for match in COORD_PAIR_RE.finditer(raw):
        point = _valid_point(match.group(1), match.group(2))
        if point:
            return point
    return None, None

def clean_place(raw, base=None):
    """받은 값으로 저장할 위치를 다듬는다. 좌표가 한쪽만 오면 둘 다 버린다."""
    raw = raw if isinstance(raw, dict) else {}
    base = base if isinstance(base, dict) else {}

    def pick(key, limit):
        if key in raw:
            return clean_text(raw.get(key), limit)
        return clean_text(base.get(key), limit)

    name = clean_text(raw.get("name") if "name" in raw else base.get("name"), 60) or "장소"
    category = pick("category", 10)
    if category not in PLACE_CATEGORIES:
        category = "기타"
    address = pick("address", 120)
    memo = pick("memo", 200)
    day_label = pick("day_label", 20)

    # 링크는 사용자가 직접 준 것만 새로 쓰고, 안 줬으면 기존 값을 참고한다
    explicit_link = "link" in raw or "maps_url" in raw
    link = clean_text(raw.get("link") if "link" in raw else raw.get("maps_url"), 400)
    if not link and not explicit_link:
        link = clean_text(base.get("maps_url"), 400)

    lat_raw = raw.get("lat") if "lat" in raw else base.get("lat")
    lng_raw = raw.get("lng") if "lng" in raw else base.get("lng")
    point = _valid_point(lat_raw, lng_raw)
    if point is None:
        # 좌표가 없거나 깨졌으면 링크·글에서 한 번 더 읽어 본다
        point = parse_coords(link)
    lat, lng = point if point else (None, None)

    moved = ("lat" in raw or "lng" in raw) and (
        lat is None or float(lat) != float(base.get("lat") or 0)
        or float(lng) != float(base.get("lng") or 0)
    )
    maps_url = ""
    if link.startswith("http://") or link.startswith("https://"):
        maps_url = link
    if lat is not None and (moved or not maps_url):
        # 좌표를 새로 주고 링크를 따로 주지 않았으면 좌표로 만든 링크를 쓴다
        maps_url = google_maps_url(lat, lng)
    return {
        "name": name, "category": category, "address": address, "memo": memo,
        "day_label": day_label, "lat": lat, "lng": lng, "maps_url": maps_url,
    }

# 처음 한 번 넣어 두는 위치 — 견본 여행(trip-sample-osaka)의 공용 예시 장소다.
# 좌표는 maps geocode 조회 결과 그대로다. 지어내지 않는다.
SEED_PLACES = [
    {
        "id": "pl-sample-seoul",
        "name": "서울역",
        "category": "집합",
        "address": "Seoul Station (Subway), 2 Sejong-daero 18-gil, 소공동 Jung District, Seoul",
        "lat": 37.555946,
        "lng": 126.972317,
        "maps_url": "https://www.google.com/maps?q=37.555946,126.972317",
        "memo": "예시 출발지 · 공항철도로 인천공항까지",
        "day_label": "",
    },
    {
        "id": "pl-sample-icn",
        "name": "인천국제공항 T2",
        "category": "공항",
        "address": "Incheon Airport Terminal 2, 272 Gonghang-ro, Jung-gu, Incheon",
        "lat": 37.4688875,
        "lng": 126.433359,
        "maps_url": "https://www.google.com/maps?q=37.468887,126.433359",
        "memo": "예시 항공편 출발",
        "day_label": "",
    },
    {
        "id": "pl-sample-kix",
        "name": "간사이국제공항",
        "category": "공항",
        "address": "Kansai International Airport (KIX), 1 Senshūkūkōkita, Izumisano, Osaka 549-0001",
        "lat": 34.4319994,
        "lng": 135.2366019,
        "maps_url": "https://www.google.com/maps?q=34.431999,135.236602",
        "memo": "예시 항공편 도착 · 난카이 공항선",
        "day_label": "",
    },
    {
        "id": "pl-sample-osaka",
        "name": "오사카역",
        "category": "기타",
        "address": "3-chōme-1-1 Umeda, Kita Ward, Osaka, 530-0001",
        "lat": 34.7024854,
        "lng": 135.4959506,
        "maps_url": "https://www.google.com/maps?q=34.702485,135.495951",
        "memo": "예시 도착지 · 우메다",
        "day_label": "",
    },
    {
        "id": "pl-sample-kyoto",
        "name": "교토역",
        "category": "기타",
        "address": "Higashishiokōji Kamadonochō, Shimogyo Ward, Kyoto, 600-8216",
        "lat": 34.985849,
        "lng": 135.7587667,
        "maps_url": "https://www.google.com/maps?q=34.985849,135.758767",
        "memo": "예시 3일차 · JR 신쾌속",
        "day_label": "",
    },
]

def seed_places(conn):
    """기본 여행의 저장 위치를 처음 한 번만 넣는다 (지운 사람에게 다시 생기지 않게 표시를 남긴다)."""
    marker = "places_seeded:" + SEED_TRIP_ID
    if conn.execute("SELECT v FROM kv WHERE k=?", (marker,)).fetchone():
        return False
    row = conn.execute("SELECT COUNT(*) FROM trips WHERE id=?", (SEED_TRIP_ID,)).fetchone()
    if not row or not row[0]:
        return False
    count = conn.execute(
        "SELECT COUNT(*) FROM places WHERE trip_id=?", (SEED_TRIP_ID,)
    ).fetchone()
    now = time.time()
    if not (count and count[0]):
        for idx, item in enumerate(SEED_PLACES):
            stamp = now + idx * 0.001  # 넣은 순서대로 보이게 (같은 시각이면 이름순으로 섞인다)
            conn.execute(
                "INSERT OR IGNORE INTO places(" + ",".join(PLACE_COLUMNS) + ")"
                " VALUES(" + ",".join("?" * len(PLACE_COLUMNS)) + ")",
                (
                    item["id"], SEED_TRIP_ID, item["name"], item["category"], item["address"],
                    item["lat"], item["lng"], item["maps_url"], item["memo"], item["day_label"],
                    stamp, stamp,
                ),
            )
    conn.execute("INSERT OR REPLACE INTO kv(k,v) VALUES(?,?)", (marker, "1"))
    return True

# ------------------------------------------------------- 숙소 후보(비교)

LODGING_COLUMNS = (
    "id", "trip_id", "name", "booking_url", "location", "place_id",
    "lat", "lng", "maps_url", "price", "currency", "checkin", "checkout",
    "nights", "status", "memo", "image_data", "image_name",
    "created_at", "updated_at", "deleted_at",
)

# 캡처(data URL)는 api/load 에 싣지 않는다. 올리는 본문(192KB) 안에 들도록 글자 수를 제한한다.
IMAGE_DATA_MAX = 160_000
IMAGE_DATA_RE = re.compile(
    r"^data:image/(jpeg|jpg|png|webp);base64,[A-Za-z0-9+/]+={0,2}$"
)

HOST_RE = re.compile(r"^https?://([^/?#]+)", re.I)
MAPS_HOST_RE = re.compile(
    r"(google\.[a-z.]+/maps|maps\.app\.goo\.gl|goo\.gl/maps|g\.co/kgs)", re.I
)

def lodging_dict(row, with_image=True):
    out = dict(zip(LODGING_COLUMNS, row))
    out["lat"] = None if out.get("lat") is None else round(float(out["lat"]), 7)
    out["lng"] = None if out.get("lng") is None else round(float(out["lng"]), 7)
    out["price"] = float(out.get("price") or 0)
    out["nights"] = int(out.get("nights") or 0)
    out["has_image"] = bool(out.get("image_data"))
    out["image_name"] = out.get("image_name") or ""
    deleted_at = out.get("deleted_at")
    out["deleted_at"] = None if deleted_at in (None, "") else float(deleted_at)
    out["deleted"] = out["deleted_at"] is not None
    if not with_image:
        # api/load 는 카드에 보이는 값만 보낸다 (이미지는 api/lodging-candidates/<id>/image 로 따로)
        out["image_data"] = ""
    else:
        out["image_data"] = out.get("image_data") or ""
    return out

def lodging_all(conn, trip_id="", deleted=False):
    """숙소 후보 목록. trip_id 를 주면 그 여행의 것만.

    deleted=False 는 살아 있는 후보, True 는 지운(되살릴 수 있는) 후보만 준다.
    """
    sql = "SELECT " + ",".join(LODGING_COLUMNS) + " FROM lodging_candidates"
    where, args = [], []
    if trip_id:
        where.append("trip_id=?")
        args.append(trip_id)
    where.append("deleted_at IS NOT NULL" if deleted else "deleted_at IS NULL")
    sql += " WHERE " + " AND ".join(where)
    sql += " ORDER BY " + ("deleted_at DESC, id" if deleted else "created_at, id")
    return [lodging_dict(row, with_image=False) for row in conn.execute(sql, args).fetchall()]

def host_label(url):
    """이름을 비워 두고 링크만 준 경우: 구글 지도면 장소 이름, 아니면 주소의 호스트를 쓴다."""
    url = str(url or "")
    m = HOST_RE.match(url)
    if not m:
        return ""
    if MAPS_HOST_RE.search(url):
        hit = re.search(r"/place/([^/@?]+)", url)
        if hit:
            name = hit.group(1).replace("+", " ").replace("%20", " ").strip()
            if name:
                return name[:40]
        return ""
    host = m.group(1).lower()
    if host.startswith("www."):
        host = host[4:]
    return host.split(":")[0][:40]

def clean_https(value, limit=500):
    """화면에 링크로 걸 수 있는 http(s) 주소만 남긴다 (https 로 맞춘다)."""
    url = clean_text(value, limit)
    if not url:
        return ""
    if url.startswith("//"):
        url = "https:" + url
    if not re.match(r"^https?://\S+$", url, re.I):
        return ""
    if url[:7].lower() == "http://":
        url = "https://" + url[7:]
    return url

def fill_candidate_place(conn, raw):
    """저장 위치를 골랐으면 그 좌표·주소·지도 링크를 후보에 채워 준다."""
    raw = dict(raw) if isinstance(raw, dict) else {}
    place_id = clean_text(raw.get("place_id"), 40)
    if not place_id:
        return raw
    row = conn.execute(
        "SELECT " + ",".join(PLACE_COLUMNS) + " FROM places WHERE id=?", (place_id,)
    ).fetchone()
    if not row:
        return raw
    place = place_dict(row)
    if raw.get("lat") is None or raw.get("lng") is None:
        raw["lat"], raw["lng"] = place["lat"], place["lng"]
    if not clean_text(raw.get("location"), 120):
        raw["location"] = place["address"] or place["name"]
    if not clean_https(raw.get("maps_url")):
        raw["maps_url"] = place["maps_url"]
    return raw

def clean_image_data(value):
    """올린 캡처(data URL)를 검사한다. 너무 크거나 그림이 아니면 ValueError."""
    text = str(value or "").strip()
    if not text:
        return ""
    if len(text) > IMAGE_DATA_MAX:
        raise ValueError("이미지가 너무 커요. 조금 줄여서 다시 올려 주세요.")
    if not IMAGE_DATA_RE.match(text):
        raise ValueError("이미지 파일(jpeg·png)만 올릴 수 있어요.")
    return text

def clean_candidate(raw, base=None):
    """숙소 후보 한 줄을 다듬는다. raw 에 온 값만 덮고 나머지는 base 를 둔다."""
    raw = raw if isinstance(raw, dict) else {}
    base = base if isinstance(base, dict) else {}

    def pick(key, limit):
        if key in raw:
            return clean_text(raw.get(key), limit)
        return clean_text(base.get(key), limit)

    booking_url = clean_https(
        raw.get("booking_url") if "booking_url" in raw else base.get("booking_url")
    )
    name = pick("name", 80) or host_label(booking_url) or "숙소"
    location = pick("location", 120)
    place_id = pick("place_id", 40)
    memo = pick("memo", 200)

    status = pick("status", 6)
    if status not in LODGING_STATUS:
        status = "후보"
    currency = pick("currency", 3)
    if currency not in CUR_VALUES:
        currency = "KRW"

    price = raw["price"] if "price" in raw else base.get("price", 0)
    price = clean_num(price, 0, 1_000_000_000, 0) or 0

    checkin = clean_date(raw.get("checkin") if "checkin" in raw else base.get("checkin"))
    checkout = clean_date(raw.get("checkout") if "checkout" in raw else base.get("checkout"))
    if checkin and checkout and checkout < checkin:
        checkout = checkin
    nights = raw["nights"] if "nights" in raw else base.get("nights", 0)
    nights = int(clean_num(nights, 0, 60, 0) or 0)
    if not nights:
        nights = date_nights(checkin, checkout)

    # 캡처: 새로 온 값만 바꾸고, 안 주면 기존 그림을 그대로 둔다
    if "image_data" in raw:
        image_data = clean_image_data(raw.get("image_data"))
    else:
        image_data = base.get("image_data") or ""
    image_name = clean_text(
        raw.get("image_name") if "image_name" in raw else base.get("image_name"), 80
    )
    if not image_data:
        image_name = ""

    # 좌표: 직접 준 값 → 붙여 넣은 링크 → 위치 글 순서로 읽는다
    point = _valid_point(
        raw.get("lat") if "lat" in raw else base.get("lat"),
        raw.get("lng") if "lng" in raw else base.get("lng"),
    )
    if not point or point[0] is None:
        point = None
        hit = parse_coords(booking_url)
        if hit and hit[0] is not None:
            point = hit
    if not point and location:
        hit = parse_coords(location)
        if hit and hit[0] is not None:
            point = hit
    lat, lng = point if point else (None, None)

    maps_url = ""
    if booking_url and MAPS_HOST_RE.search(booking_url):
        maps_url = booking_url
    if lat is not None and lng is not None and not maps_url:
        maps_url = google_maps_url(lat, lng)
    if not maps_url:
        maps_url = clean_https(
            raw.get("maps_url") if "maps_url" in raw else base.get("maps_url")
        )

    return {
        "name": name, "booking_url": booking_url, "location": location,
        "place_id": place_id, "lat": lat, "lng": lng, "maps_url": maps_url,
        "price": price, "currency": currency, "checkin": checkin,
        "checkout": checkout, "nights": nights, "status": status, "memo": memo,
        "image_data": image_data, "image_name": image_name,
    }

# ---------------------------------------------------- 하단 개발자 앱 목록 값

def clean_dev_apps(raw):
    """목록 하나를 검사해 다듬는다. 잘못된 값이면 ValueError(한국어 안내)."""
    if not isinstance(raw, list):
        raise ValueError("목록 모양이 아니에요.")
    out = []
    for i, item in enumerate(raw):
        if not isinstance(item, dict):
            continue
        label = clean_text(item.get("label"), DEV_LABEL_MAX)
        url = clean_text(item.get("url"), DEV_URL_MAX)
        kind = clean_text(item.get("kind"), 10) or "web"
        if kind not in DEV_KINDS:
            kind = "web"
        if not label:
            raise ValueError("%d번째 항목의 이름이 비어 있어요." % (i + 1))
        if not DEV_URL_RE.match(url):
            raise ValueError("%d번째 항목의 주소는 https:// 또는 pickle://mini-app?id=… 여야 해요." % (i + 1))
        out.append({
            "id": clean_text(item.get("id"), 60) or ("item-%d" % (i + 1)),
            "label": label, "url": url, "kind": kind, "order": i + 1,
        })
    if len(out) > DEV_APPS_MAX:
        raise ValueError("하단 목록은 %d개까지만 넣을 수 있어요." % DEV_APPS_MAX)
    return out

def dev_apps_from_meta(conn):
    row = conn.execute("SELECT v FROM kv WHERE k=?", (DEV_APPS_KEY,)).fetchone()
    if row:
        try:
            return clean_dev_apps(json.loads(row[0]))
        except (TypeError, ValueError):
            pass
    return [dict(x) for x in DEFAULT_DEV_APPS]

def payload_dict(conn, created_id=None, ident=None):
    """이 요청을 보낸 사람에게 보여도 되는 것만 담는다.

    - 앱이 스스로 부르는 api/load 에는 신원이 없다 → '보기 전용'과 같게 공유 중인 여행만.
    - 로그인한 사람: 내가 만든 여행 + 내가 승인받아 들어간 공유 여행.
    - 그 밖의 여행은 목록에도, JSON 에도 싣지 않는다 (남의 비공개 여행은 한 줄도 안 나간다).
    """
    ident = ident if isinstance(ident, dict) else identity(conn)
    bind_invites(conn, ident)
    allowed = accessible_trip_ids(conn, ident)
    rows = conn.execute(
        "SELECT id, doc, owner_id, visibility, share_code, link_public FROM trips"
    ).fetchall()
    trips = []
    for trip_id, blob, owner_id, visibility, share_code, link_public in rows:
        if trip_id not in allowed:
            continue
        try:
            item = trip_public(json.loads(blob))
        except (TypeError, ValueError):
            continue
        item.update(trip_share_out(
            conn, trip_id, owner_id or "", visibility or "private", share_code or "", ident,
            link_public or 0,
        ))
        trips.append(item)
    trips.sort(key=trip_order)
    data = {
        "ok": True, "version": VERSION, "rev": current_rev(conn), "trips": trips,
        "places": [p for p in places_all(conn) if p.get("trip_id") in allowed],
        "lodging_candidates": [
            c for c in lodging_all(conn) if c.get("trip_id") in allowed
        ],
        "deleted_candidates": [
            c for c in lodging_all(conn, deleted=True) if c.get("trip_id") in allowed
        ],
        "dev_apps": dev_apps_from_meta(conn),
        "is_owner": ident.get("owner", False),
        "my_user_id": ident.get("uid", ""),
        "my_handle": ident.get("handle", ""),
        "access": ("owner" if ident.get("owner") else
                   "member" if ident.get("uid") else "viewer"),
        "join_requests": join_requests(conn, ident),
    }
    if ident.get("owner"):
        # 사람 수는 방장에게만. seed 는 방장 신원을 아는 이 순간에만 돌린다.
        try:
            seed_app_visitors(conn)
        except sqlite3.Error:
            pass
        data["owner_stats"] = owner_stats(conn)
    if created_id:
        data["created_id"] = created_id
    return data

def payload(conn, created_id=None, ident=None):
    return jsonify(payload_dict(conn, created_id, ident))

# ------------------------------------------------------------------------ clean

def clean_text(value, limit):
    if value is None:
        return ""
    if not isinstance(value, str):
        value = str(value)
    value = re.sub(r"[\x00-\x08\x0b\x0c\x0e-\x1f]", "", value)
    return value.strip()[:limit]

def clean_num(value, low, high, default=None):
    try:
        num = float(value)
    except (TypeError, ValueError):
        return default
    if num != num:
        return default
    return max(low, min(high, num))

def clean_date(value):
    value = clean_text(value, 10)
    return value if DATE_RE.match(value) else ""

def clean_time(value):
    value = clean_text(value, 5)
    return value if TIME_RE.match(value) else ""

def date_nights(check_in, check_out):
    """체크인·체크아웃 사이의 박 수. 날짜가 온전하지 않으면 0."""
    try:
        d1 = datetime.date.fromisoformat(check_in or "")
        d2 = datetime.date.fromisoformat(check_out or "")
    except ValueError:
        return 0
    return max(0, min(60, (d2 - d1).days))

# ---------------------------------------------------- 해외여행 준비(유심·보험)

def clean_flag(value, default=1):
    """0/1 로 저장하는 표시값. 비어 있으면 default."""
    if value is None:
        return default
    if isinstance(value, str):
        return 0 if value.strip().lower() in ("0", "false", "no", "") else 1
    return 0 if not value else 1

def is_overseas_of(doc):
    """해외여행인가. 예전에 저장된 여행 문서에는 이 값이 없어 1(해외)로 본다."""
    return clean_flag((doc or {}).get("is_overseas", 1))

def prep_item_out(raw):
    """저장된 준비 항목을 읽기용으로만 정리한다 (값을 새로 만들지 않는다)."""
    raw = raw if isinstance(raw, dict) else {}
    status = clean_text(raw.get("status"), 6)
    cur = clean_text(raw.get("currency"), 3)
    try:
        stamp = round(float(raw.get("updated_at") or 0), 3)
    except (TypeError, ValueError):
        stamp = 0.0
    return {
        "status": status if status in PREP_STATUS else "todo",
        "provider": clean_text(raw.get("provider"), PREP_PROVIDER_MAX),
        "cost": round(float(clean_num(raw.get("cost"), 0, PREP_COST_MAX, 0) or 0), 2),
        "currency": cur if cur in CUR_VALUES else "KRW",
        "memo": clean_text(raw.get("memo"), PREP_MEMO_MAX),
        "updated_at": stamp,
    }

def prep_of(doc):
    """여행 문서의 준비 항목을 늘 두 항목(usim·insurance) 꼴로 돌려준다."""
    src = doc.get("prep") if isinstance(doc.get("prep"), dict) else {}
    return {key: prep_item_out(src.get(key)) for key in PREP_KEYS}

def clean_prep_item(raw, base=None):
    """raw 에 들어온 값만 덮고, 없으면 base(기존 값)를 그대로 둔다. 쓸 때 한 번 부른다."""
    raw = raw if isinstance(raw, dict) else {}
    out = prep_item_out(base)
    if "status" in raw:
        status = clean_text(raw.get("status"), 6)
        out["status"] = status if status in PREP_STATUS else out["status"]
    if "provider" in raw:
        out["provider"] = clean_text(raw.get("provider"), PREP_PROVIDER_MAX)
    if "cost" in raw:
        out["cost"] = round(float(clean_num(raw.get("cost"), 0, PREP_COST_MAX, 0) or 0), 2)
    if "currency" in raw:
        cur = clean_text(raw.get("currency"), 3)
        out["currency"] = cur if cur in CUR_VALUES else out["currency"]
    if "memo" in raw:
        out["memo"] = clean_text(raw.get("memo"), PREP_MEMO_MAX)
    out["updated_at"] = round(time.time(), 3)
    return out

def trip_public(doc):
    """응답에 싣는 여행 문서 — 해외여행 표시와 준비 항목을 늘 같은 모양으로 채운다."""
    out = dict(doc)
    out["is_overseas"] = is_overseas_of(doc)
    out["prep"] = prep_of(doc)
    return out

def clean_entry(kind, raw, base=None):
    """raw 에 들어온 값만 덮고, 없으면 base(기존 값)를 그대로 둔다."""
    raw = raw if isinstance(raw, dict) else {}
    base = base if isinstance(base, dict) else {}
    out = {}
    for key, limit in FIELDS[kind].items():
        if key in ("amount", "nights"):
            continue
        out[key] = clean_text(raw[key] if key in raw else base.get(key), limit)
    if kind == "flight":
        out["team"] = out["team"] if out["team"] in TEAM_VALUES else "ALL"
        out["dir"] = out["dir"] if out["dir"] in DIR_VALUES else "out"
        out["date"] = clean_date(out["date"])
        out["dep"] = clean_time(out["dep"])
        out["arr"] = clean_time(out["arr"])
        out["cur"] = out["cur"] if out["cur"] in CUR_VALUES else "KRW"
        out["payer"] = out["payer"] if out["payer"] in PAYER_VALUES else (
            "B" if out["team"] == "B" else "A")
        out["scope"] = out["scope"] if out["scope"] in SCOPE_VALUES else (
            out["team"] if out["team"] in ("A", "B") else "ALL")
        amount = raw["amount"] if "amount" in raw else base.get("amount", 0)
        out["amount"] = clean_num(amount, 0, 1_000_000_000, 0)
    elif kind == "stay":
        out["check_in"] = clean_date(out["check_in"])
        out["check_out"] = clean_date(out["check_out"])
        if out["check_in"] and out["check_out"] and out["check_out"] < out["check_in"]:
            out["check_out"] = out["check_in"]
        nights = raw["nights"] if "nights" in raw else base.get("nights", 0)
        nights = int(clean_num(nights, 0, 60, 0) or 0)
        if not nights:
            nights = date_nights(out["check_in"], out["check_out"])
        out["nights"] = nights
        out["cur"] = out["cur"] if out["cur"] in CUR_VALUES else "KRW"
        out["payer"] = out["payer"] if out["payer"] in PAYER_VALUES else "A"
        out["scope"] = out["scope"] if out["scope"] in SCOPE_VALUES else "ALL"
        amount = raw["amount"] if "amount" in raw else base.get("amount", 0)
        out["amount"] = clean_num(amount, 0, 1_000_000_000, 0)
    elif kind == "plan":
        out["team"] = out["team"] if out["team"] in TEAM_VALUES else "ALL"
        out["date"] = clean_date(out["date"])
        out["time"] = clean_time(out["time"])
    elif kind == "expense":
        out["cur"] = out["cur"] if out["cur"] in CUR_VALUES else "KRW"
        out["payer"] = out["payer"] if out["payer"] in PAYER_VALUES else "A"
        out["scope"] = out["scope"] if out["scope"] in SCOPE_VALUES else "ALL"
        out["cat"] = out["cat"] if out["cat"] in CAT_VALUES else "other"
        if out["cat"] == "transport":  # 예전 이름이 들어오면 이름·내용으로 가른다
            out["cat"] = split_legacy_cat(out.get("title", "") + " " + out.get("memo", ""))
        out["date"] = clean_date(out["date"])
        amount = raw["amount"] if "amount" in raw else base.get("amount", 0)
        out["amount"] = clean_num(amount, 0, 1_000_000_000, 0)
    elif kind == "transfer":
        out["team"] = out["team"] if out["team"] in TEAM_VALUES else "A"
        out["leg"] = out["leg"] if out["leg"] in LEG_VALUES else "home"
        out["mode"] = out["mode"] if out["mode"] in MODE_VALUES else "bus"
        out["cur"] = out["cur"] if out["cur"] in CUR_VALUES else "KRW"
        out["scope"] = out["scope"] if out["scope"] in SCOPE_VALUES else "A"
        out["date"] = clean_date(out["date"])
        fare = raw["fare"] if "fare" in raw else base.get("fare", 0)
        out["fare"] = clean_num(fare, 0, 10_000_000, 0)
        people = raw["travelers"] if "travelers" in raw else base.get("travelers", 1)
        out["travelers"] = int(clean_num(people, 1, 20, 1) or 1)
        out["roundtrip"] = 1 if bool(raw.get("roundtrip", base.get("roundtrip", 0))) else 0
        days = raw["park_days"] if "park_days" in raw else base.get("park_days", 0)
        out["park_days"] = int(clean_num(days, 0, 60, 0) or 0)
        extra = raw["extra"] if "extra" in raw else base.get("extra", 0)
        out["extra"] = clean_num(extra, 0, 1_000_000, 0)
        # 공항 이동 계산기(자차) — 주차비·통행료·할인·입출차 시각
        out["airport"] = out["airport"] if out["airport"] in AIRPORT_NAMES else ""
        out["park_kind"] = out["park_kind"] if out["park_kind"] in AIRPORT_PARKING else ""
        out["vehicle"] = out["vehicle"] if out["vehicle"] in VEHICLE_DISCOUNT else ""
        out["in_at"] = clean_text(out["in_at"], 16).replace(" ", "T")
        out["out_at"] = clean_text(out["out_at"], 16).replace(" ", "T")
        for key in ("park_fee", "toll"):
            val = raw[key] if key in raw else base.get(key, 0)
            out[key] = clean_num(val, 0, 100_000_000, 0)
        disc = raw["discount"] if "discount" in raw else base.get("discount", 0)
        out["discount"] = int(clean_num(disc, 0, 100, 0) or 0)
        mins = raw["park_hours"] if "park_hours" in raw else base.get("park_hours", 0)
        out["park_hours"] = int(clean_num(mins, 0, 60 * 24 * 60, 0) or 0)
    return out

def transfer_subtotal(tr):
    """이동 수단별 소계(해당 통화). 택시는 1대 요금, 자차는 주차비+통행료(예전 기록은 주차×일수+통행료·주유)."""
    fare = float(tr.get("fare") or 0)
    people = max(1, int(tr.get("travelers") or 1))
    mode = tr.get("mode") or "bus"
    if mode == "car":
        park_fee = float(tr.get("park_fee") or 0)
        toll = float(tr.get("toll") or 0)
        if park_fee or toll:
            return int(round(park_fee + toll))
        days = max(0, int(tr.get("park_days") or 0))
        return fare * days + float(tr.get("extra") or 0)
    per = fare if mode == "taxi" else fare * people
    return per * (2 if tr.get("roundtrip") else 1)

def clean_trip_fields(doc, raw, creating=False):
    """raw 의 값으로 doc 를 갱신한다. creating 이면 기본값을 채운다."""
    if "title" in raw or creating:
        title = clean_text(raw.get("title"), 60)
        if title:
            doc["title"] = title
        elif creating:
            doc["title"] = "새 여행"
    if "place" in raw or creating:
        doc["place"] = clean_text(raw.get("place"), 30)
    if "start_date" in raw or creating:
        value = clean_date(raw.get("start_date"))
        # 형식이 깨진 날짜가 오면 기존 값을 지우지 않고 그대로 둔다 (빈 값은 지우기)
        if value or not str(raw.get("start_date") or "").strip():
            doc["start_date"] = value
    if "end_date" in raw or creating:
        value = clean_date(raw.get("end_date"))
        if value or not str(raw.get("end_date") or "").strip():
            doc["end_date"] = value
    if doc.get("start_date") and doc.get("end_date") and doc["end_date"] < doc["start_date"]:
        doc["end_date"] = doc["start_date"]
    if not doc.get("start_date") and doc.get("end_date"):
        doc["start_date"] = doc["end_date"]
    if "rate" in raw or creating:
        doc["rate"] = clean_num(raw.get("rate"), 0.01, 2000, 8.23) or 8.23
    if "team_a" in raw or creating:
        doc["team_a"] = int(clean_num(raw.get("team_a"), 1, 20, 2) or 2)
    if "team_b" in raw or creating:
        doc["team_b"] = int(clean_num(raw.get("team_b"), 1, 20, 2) or 2)
    if "note" in raw:
        doc["note"] = clean_text(raw.get("note"), 300)
    if "origin" in raw or creating:
        doc["origin"] = clean_text(raw.get("origin"), 60) or SAMPLE_ORIGIN
    if "buffer_min" in raw or creating:
        doc["buffer_min"] = int(clean_num(raw.get("buffer_min"), 30, 600, 150) or 150)
    if "transit_min" in raw or creating:
        doc["transit_min"] = int(clean_num(raw.get("transit_min"), 5, 300, 85) or 85)
    if "local_transit_min" in raw or creating:
        doc["local_transit_min"] = int(clean_num(raw.get("local_transit_min"), 5, 300, 60) or 60)
    if "is_overseas" in raw or creating:
        # 새 여행은 해외여행(1)이 기본 — 국내여행이면 새 여행 만들 때 체크를 풀거나 카드에서 바꿔다
        doc["is_overseas"] = clean_flag(raw.get("is_overseas"), 1)
    return doc

def new_trip_doc(raw, now):
    doc = {
        "id": "trip-" + uuid.uuid4().hex[:10],
        "created_at": now,
        "updated_at": now,
        "entries": [],
        "sheet_url": "",
        "doc_url": "",
        "note": "",
        "origin": SAMPLE_ORIGIN,
        "buffer_min": 150,
        "transit_min": 85,
        "local_transit_min": 60,
        "is_overseas": 1,
    }
    clean_trip_fields(doc, raw if isinstance(raw, dict) else {}, creating=True)
    return doc

# ------------------------------------------------------------------------- seed

# 처음 만드는 사람(새 설치)의 견본 여행은 시트·문서 주소를 비워 둔다.
# 구글 드라이브 연동은 사람마다 따로 요청해서 그 사람 계정에 만든다 (남의 시트 주소를 기본값으로 심지 않는다).
SHEET_URL = ""
DOC_URL = ""

def seed_trip(now):
    """새로 설치한 앱에 한 번 들어가는 견본 여행 — 전부 가상의 예시다.

    실제 항공편·예약번호·주소를 심지 않는다. 항공사 '예시항공', 편명 EX101,
    예약번호 EXAMPLE-001 처럼 처음부터 예시임을 알 수 있는 값만 넣는다.
    금액도 가상이지만 계산이 맞도록 맞춰 둔다 (항공 2편·숙소 3박·공항 이동 2건).
    """
    seed_time = 1797298800.0  # 예전 견본의 지문(1797143248.0)과 겹치지 않는 값

    def entry(eid, kind, stamp, **fields):
        item = {"id": eid, "kind": kind, "created_at": stamp}
        item.update(fields)
        return item

    entries = [
        entry(
            "fl-out", "flight", seed_time,
            team="ALL", dir="out", date="2027-03-05", dep="09:20", arr="11:10",
            **{"from": "인천 ICN T2", "to": "간사이 KIX"},
            carrier="예시항공", no="EX101", cls="이코노미", dur="1시간 50분",
            booking="예약번호 EXAMPLE-001", memo="예시 항공편입니다",
            cur="KRW", payer="A", scope="ALL", amount=450000.0, expense_id="ex-fl-out",
        ),
        entry(
            "fl-ret", "flight", seed_time,
            team="ALL", dir="ret", date="2027-03-08", dep="18:40", arr="20:35",
            **{"from": "간사이 KIX", "to": "인천 ICN T2"},
            carrier="예시항공", no="EX101", cls="이코노미", dur="1시간 55분",
            booking="예약번호 EXAMPLE-001", memo="예시 항공편입니다",
            cur="KRW", payer="A", scope="ALL", amount=450000.0, expense_id="ex-fl-ret",
        ),
        entry("st-1", "stay", seed_time, hotel="예시 호텔 · 오사카 난바",
              check_in="2027-03-05", check_out="2027-03-08", nights=3,
              cur="KRW", payer="A", scope="ALL", amount=420000.0,
              memo="가상의 숙소 · 2인 1실", expense_id="ex-stay", place_id=""),
        entry("pl-1", "plan", seed_time, date="2027-03-05", time="11:10",
              place="간사이공항 도착", team="ALL", memo="예시 일정"),
        entry("pl-2", "plan", seed_time, date="2027-03-05", time="14:00",
              place="오사카역 도착", team="ALL", memo="난카이 공항선 → 난바 → JR"),
        entry("pl-3", "plan", seed_time, date="2027-03-06", time="10:00",
              place="오사카성 관광", team="ALL", memo="예시 일정"),
        entry("pl-4", "plan", seed_time, date="2027-03-07", time="09:30",
              place="교토역 도착", team="ALL", memo="JR 신쾌속"),
        entry("pl-5", "plan", seed_time, date="2027-03-08", time="18:40",
              place="간사이공항 출발", team="ALL", memo="예시 일정"),
        entry("mm-1", "memo", seed_time, text=SAMPLE_NOTE),
        entry("tr-1", "transfer", seed_time, team="ALL", leg="home", route="서울역 ↔ 인천공항 T2",
              mode="rail", cur="KRW", fare=13000.0, travelers=2, roundtrip=1, park_days=0, extra=0.0,
              scope="ALL", date="2027-03-05", expense_id="ex-tr-1",
              note="공항철도 직통열차 · 성인 13,000원 · 약 51분"),
        entry("tr-2", "transfer", seed_time, team="ALL", leg="local", route="간사이공항 ↔ 난바",
              mode="rail", cur="JPY", fare=970.0, travelers=2, roundtrip=1, park_days=0, extra=0.0,
              scope="ALL", date="2027-03-05", expense_id="ex-tr-2",
              note="난카이 공항급행 · 970엔 · 약 45분"),
        # 위 항목들의 금액이 그대로 들어오는 정산 줄 (앱에서 '정산 반영'을 누른 것과 같은 모양)
        entry("ex-fl-out", "expense", seed_time, date="2027-03-05", title="예시항공 EX101",
              cur="KRW", payer="A", scope="ALL", memo="자동 반영", cat="flight", amount=450000.0),
        entry("ex-fl-ret", "expense", seed_time, date="2027-03-08", title="예시항공 EX101",
              cur="KRW", payer="A", scope="ALL", memo="자동 반영", cat="flight", amount=450000.0),
        entry("ex-stay", "expense", seed_time, date="2027-03-05", title="예시 호텔 · 오사카 난바",
              cur="KRW", payer="A", scope="ALL", memo="3박 · 자동 반영", cat="lodging",
              amount=420000.0),
        entry("ex-tr-1", "expense", seed_time, date="2027-03-05",
              title="공항 이동 · 서울역 ↔ 인천공항 T2",
              cur="KRW", payer="A", scope="ALL", memo="자동 반영", cat="airport_transfer",
              amount=26000.0),
        entry("ex-tr-2", "expense", seed_time, date="2027-03-05",
              title="여행지 교통 · 간사이공항 ↔ 난바",
              cur="KRW", payer="A", scope="ALL", memo="자동 반영", cat="local_transport",
              amount=16490.0),
    ]

    return {
        "id": SEED_TRIP_ID,
        "title": SAMPLE_TRIP_TITLE,
        "place": "오사카 · 교토",
        "start_date": "2027-03-05",
        "end_date": "2027-03-08",
        "rate": 8.5,
        "team_a": 2,
        "team_b": 2,
        "origin": SAMPLE_ORIGIN,
        "buffer_min": 150,
        "transit_min": 85,
        "local_transit_min": 45,
        "is_overseas": 1,
        "note": SAMPLE_NOTE,
        "sheet_url": SHEET_URL,
        "doc_url": DOC_URL,
        "prep": {
            "usim": {"status": "done", "provider": "예시 eSIM 3GB · 5일", "cost": 12000,
                     "currency": "KRW", "memo": "가상의 예시", "updated_at": seed_time},
            "insurance": {"status": "done", "provider": "예시 여행자 보험", "cost": 15000,
                          "currency": "KRW", "memo": "가상의 예시", "updated_at": seed_time},
        },
        "created_at": seed_time,
        "updated_at": seed_time,
        "entries": entries,
    }

def split_legacy_cat(text):
    """예전 '교통' 한 줄을 '공항 이동'과 '여행지 교통비' 중 하나로 가른다."""
    body = (text or "").lower()
    for word in AIRPORT_WORDS:
        if word in body:
            return "airport_transfer"
    return "local_transport"

CAT_SPLIT_KEY = "cat_split_v9"

def migrate_cat_split(conn):
    """한 번만: 저장된 '교통' 비용을 공항 이동 / 여행지 교통비로 나눠 둔다.

    지우는 것이 아니라 분류 이름만 바꾸므로 금액·내용은 하나도 사라지지 않는다.
    이미 한 번 돌았으면(kv 표시) 아무것도 하지 않는다.
    """
    row = conn.execute("SELECT v FROM kv WHERE k=?", (CAT_SPLIT_KEY,)).fetchone()
    if row:
        return
    conn.execute("BEGIN IMMEDIATE")
    try:
        row = conn.execute("SELECT v FROM kv WHERE k=?", (CAT_SPLIT_KEY,)).fetchone()
        if row:
            conn.execute("COMMIT")
            return
        changed = 0
        rows = conn.execute("SELECT id, doc FROM trips").fetchall()
        for trip_id, blob in rows:
            try:
                doc = json.loads(blob)
            except (TypeError, ValueError):
                continue
            hit = False
            for entry in doc.get("entries") or []:
                if entry.get("kind") != "expense":
                    continue
                cat = entry.get("cat") or ""
                if cat in CAT_VALUES and cat != "transport":
                    continue
                entry["cat"] = split_legacy_cat(
                    (entry.get("title") or "") + " " + (entry.get("memo") or "")
                )
                hit = True
                changed += 1
            if hit:
                doc["updated_at"] = time.time()
                conn.execute(
                    "UPDATE trips SET doc=?, updated_at=? WHERE id=?",
                    (json.dumps(doc, ensure_ascii=False), doc["updated_at"], trip_id),
                )
        conn.execute(
            "INSERT OR REPLACE INTO kv(k,v) VALUES(?,?)", (CAT_SPLIT_KEY, str(changed))
        )
        if changed:
            bump_rev(conn)
        conn.execute("COMMIT")
    except Exception:
        conn.execute("ROLLBACK")
        raise

# --------------------------------- 예전 견본(만든 사람의 진짜 여행) 정리 (r14)
# r13 까지는 앱을 새로 설치한 사람마다 '만든 사람의 진짜 후쿠오카 여행'을 견본으로 심었다.
# 그래서 남이 설치하고 신뢰하기를 누르면 남의 항공편·예약번호·집 주소·비용이 그대로 보였다.
# 이번 판을 받은 사본은 아래 규칙으로 그 견본을 한 번만 지운다.
LEGACY_SEED_TRIP_ID = "trip-2027-01-fukuoka"
LEGACY_SEED_OID = "a0edd1fc-cc19-48ea-85b7-361e19358940"  # 만든 사람의 원본 DB
LEGACY_SEED_STAMP = 1797143248.0  # r13 이 심을 때 찍은 created_at (견본의 지문)
LEGACY_SEED_TITLE = "2027.01 후쿠오카 · 기타큐슈"
LEGACY_PURGE_KEY = "migr_purge_leaked_seed"

def leaked_seed_evidence(doc):
    """이 여행 문서가 예전 견본(만든 사람의 진짜 후쿠오카 여행)인지 — 지워도 되는 근거.

    예약번호나 집 주소 같은 값을 코드에 적어 두지 않는다. r13 이 견본을 심을 때
    늘 같은 created_at(1797143248.0)을 찍었기 때문에, 그 지문과 제목만으로 가른다.
    """
    if not isinstance(doc, dict):
        return False
    if clean_text(doc.get("title"), 60) == LEGACY_SEED_TITLE:
        return True
    try:
        return float(doc.get("created_at") or 0) == LEGACY_SEED_STAMP
    except (TypeError, ValueError):
        return False

def live_shared_room(conn, trip_id):
    """사람이 실제로 승인되어 들어와 있는 공유 방인가 — 이런 여행은 절대 지우지 않는다."""
    row = conn.execute(
        "SELECT COUNT(*) FROM trip_members WHERE trip_id=? AND status='approved'", (trip_id,)
    ).fetchone()
    return bool(row and row[0])

def migrate_purge_leaked_seed(conn):
    """한 번만: 예전 판이 다른 사람 사본에 심어 둔 견본 여행을 지운다.

    지우지 않는 경우(이중 안전장치) — 하나라도 걸리면 그대로 둔다:
      ① 주인이 만든 사람(a0edd1fc-…)의 원본 DB
      ② 사람이 승인되어 실제로 함께 쓰는 공유 방(share_code 가 있고 승인된 동행이 있음)
      ③ 시트·문서로 이어 둔 여행(sheet_url·doc_url 이 있음 = 진짜 쓰는 여행)
      ④ 주인을 모르는 여행(owner_id 가 빔)
      ⑤ 견본 흔적이 없는 여행(다른 사람이 새로 만든 여행일 수 있음)
    지운 뒤 여행이 0건이면 ensure_seed 가 가상의 예시(trip-sample-osaka)를 새로 넣는다.
    """
    row = conn.execute("SELECT v FROM kv WHERE k=?", (LEGACY_PURGE_KEY,)).fetchone()
    if row:
        return 0
    row = conn.execute(
        "SELECT doc, owner_id, share_code FROM trips WHERE id=?", (LEGACY_SEED_TRIP_ID,)
    ).fetchone()
    keep = True
    seed_origin = ""
    if row:
        blob, owner_id, share_code = row
        owner_id = clean_text(owner_id, 80)
        share_code = clean_text(share_code, 6)
        try:
            doc = json.loads(blob)
        except (TypeError, ValueError):
            doc = {}
        doc = doc if isinstance(doc, dict) else {}
        linked = clean_text(doc.get("sheet_url"), 400) or clean_text(doc.get("doc_url"), 400)
        seed_origin = clean_text(doc.get("origin"), 60)
        keep = (
            owner_id == LEGACY_SEED_OID                        # ① 원본 DB
            or (bool(share_code) and live_shared_room(conn, LEGACY_SEED_TRIP_ID))  # ② 공유 방
            or bool(linked)                                    # ③ 시트·문서로 이어 둔 여행
            or not owner_id                                    # ④ 주인을 모르는 여행
            or not leaked_seed_evidence(doc)                   # ⑤ 견본 흔적 없음
        )
    if keep:
        conn.execute("INSERT OR REPLACE INTO kv(k,v) VALUES(?,'kept')", (LEGACY_PURGE_KEY,))
        save(conn)
        return 0
    conn.execute("BEGIN IMMEDIATE")
    try:
        row = conn.execute("SELECT v FROM kv WHERE k=?", (LEGACY_PURGE_KEY,)).fetchone()
        if row:
            conn.execute("COMMIT")
            return 0
        # 이 여행에 붙어 있던 동행·장소·숙소 후보·사람 수 기록까지 함께 걷어낸다
        people = {
            clean_text(r[0], 80) for r in conn.execute(
                "SELECT user_id FROM trip_members WHERE trip_id=?", (LEGACY_SEED_TRIP_ID,)
            ).fetchall()
        }
        people.discard("")
        for table in ("trip_members", "places", "lodging_candidates"):
            conn.execute("DELETE FROM %s WHERE trip_id=?" % table, (LEGACY_SEED_TRIP_ID,))
        conn.execute("DELETE FROM trips WHERE id=?", (LEGACY_SEED_TRIP_ID,))
        my_owner = owner_uid_of(conn)
        for uid in people:
            if uid and uid != my_owner:
                conn.execute(
                    "DELETE FROM app_visitors WHERE user_id=? AND role!='owner'", (uid,)
                )
        # 견본이 견본 출발지를 그대로 넣어 둔 설정만 비운다 (그 사람이 적은 값은 그대로)
        if seed_origin:
            for uid, prefs_blob in conn.execute(
                "SELECT user_id, prefs FROM user_prefs"
            ).fetchall():
                try:
                    prefs = json.loads(prefs_blob)
                except (TypeError, ValueError):
                    continue
                if not isinstance(prefs, dict):
                    continue
                if clean_text(prefs.get("start_place"), 60) != seed_origin:
                    continue
                prefs["start_place"] = ""
                conn.execute(
                    "UPDATE user_prefs SET prefs=?, updated_at=? WHERE user_id=?",
                    (json.dumps(prefs, ensure_ascii=False), time.time(), uid),
                )
        conn.execute("INSERT OR REPLACE INTO kv(k,v) VALUES(?,'purged')", (LEGACY_PURGE_KEY,))
        bump_rev(conn)
        conn.execute("COMMIT")
    except Exception:
        conn.execute("ROLLBACK")
        raise
    return 1

def ensure_seed(conn):
    # (r14) 예전 판이 남긴 견본(만든 사람의 진짜 여행)을 먼저 걷어낸다.
    # 지우고 나서 여행이 0건이면 아래에서 가상의 예시를 새로 넣는다.
    try:
        migrate_purge_leaked_seed(conn)
    except Exception:  # noqa: BLE001  (정리에 실패해도 앱은 그대로 열린다)
        pass
    row = conn.execute("SELECT COUNT(*) FROM trips").fetchone()
    if row and row[0]:
        seed_places(conn)
        migrate_cat_split(conn)
        return
    now = time.time()
    doc = seed_trip(now)
    conn.execute("BEGIN IMMEDIATE")
    try:
        row = conn.execute("SELECT COUNT(*) FROM trips").fetchone()
        if not row or not row[0]:
            conn.execute(
                "INSERT OR IGNORE INTO trips(id,doc,updated_at,owner_id,visibility,share_code)"
                " VALUES(?,?,?,?,'private','')",
                (doc["id"], json.dumps(doc, ensure_ascii=False), now, owner_uid_of(conn)),
            )
            bump_rev(conn)
        conn.execute("COMMIT")
    except Exception:
        conn.execute("ROLLBACK")
        raise
    seed_places(conn)
    migrate_cat_split(conn)

def role_refused():
    role = caller_role()
    return bool(role) and role not in ("owner", "member")

def caller_role():
    return (request.headers.get("X-User-Role") or "").strip().lower()

# ------------------------------------------------------------- 사람 수 (방장만)
def record_visitor(conn, user_id, role, name=""):
    """정상 호출(owner·member)을 사람별 한 줄로 남긴다. 익명(viewer)은 기록하지 않는다."""
    user_id = clean_text(user_id, 80)
    if not user_id or role not in ("owner", "member"):
        return
    now = time.time()
    try:
        conn.execute(
            "INSERT INTO app_visitors(user_id,name,role,first_seen,last_seen)"
            " VALUES(?,?,?,?,?) ON CONFLICT(user_id) DO UPDATE SET"
            " last_seen=excluded.last_seen,"
            " role=CASE WHEN app_visitors.role='owner' THEN 'owner' ELSE excluded.role END,"
            " name=CASE WHEN excluded.name!='' THEN excluded.name ELSE app_visitors.name END",
            (user_id, clean_text(name, 24), role, now, now),
        )
        save(conn)
    except sqlite3.Error:
        pass

def owner_stats(conn):
    """방장 화면에만 내려 줄 사람 수. total_users = 본인 포함, member_users = 본인 외."""
    try:
        rows = conn.execute("SELECT user_id, role FROM app_visitors").fetchall()
    except sqlite3.Error:
        return {"total_users": 0, "member_users": 0}
    owner_id = owner_uid_of(conn)
    members = 0
    for r in rows:
        if (r[1] or "") == "owner" or (owner_id and r[0] == owner_id):
            continue
        members += 1
    return {"total_users": len(rows), "member_users": members}

def seed_app_visitors(conn):
    """사람 수는 실제로 이 앱을 연 사람만 센다 (r14).

    예전에는 처음 한 번 여행 주인·동행·설정 저장자를 훑어 사람 수를 채워 두었다.
    그 목록이 사람 수 표시에 그대로 남아 새 설치에서도 낯선 사람이 세어졌다.
    이제는 채우지 않는다 — 처음 설치한 사람은 본인 1명부터 시작하고,
    실제 호출만 record_visitor 가 한 줄씩 남긴다.
    이미 쌓인 기록은 지우지 않는다 (원본 DB 의 사람 수가 사라지면 안 된다).
    """
    row = conn.execute("SELECT v FROM kv WHERE k='migr_app_visitors'").fetchone()
    if row and row[0] == "1":
        return
    conn.execute("INSERT OR REPLACE INTO kv(k,v) VALUES('migr_app_visitors','1')")
    save(conn)

@app.before_request
def _touch_app_visitor():
    """이 앱을 여는 정상 호출마다 그 사람을 사람 수에 남긴다 (익명은 빠진다)."""
    if not request.path.startswith("/api/"):
        return None
    uid = clean_text(request.headers.get("X-User"), 80)
    role = caller_role()
    if not uid or role not in ("owner", "member"):
        return None
    try:
        conn = connect()
        try:
            record_visitor(conn, uid, role)
        finally:
            conn.close()
    except Exception:  # noqa: BLE001  (사람 수 기록 때문에 요청을 막지 않는다)
        pass
    return None

@app.get("/api/load")
def api_load():
    """앱이 스스로 여는 길 — 신원이 없다. 누구에게나 보여도 되는 것(공유 중인 여행)만 담는다."""
    conn = connect()
    try:
        ensure_seed(conn)
        data = payload_dict(conn, None, {"uid": "", "role": "", "handle": "", "name": "", "owner": False})
        save(conn)
        return jsonify(data)
    finally:
        conn.close()

@app.get("/api/trips")
def api_trips():
    """내가 볼 수 있는 여행 목록 — 내가 만든 것 + 내가 승인받아 들어간 공유 여행만."""
    conn = connect()
    try:
        ensure_seed(conn)
        ident = identity(conn)
        data = payload_dict(conn, None, ident)
        # identity() 의 주인 귀속·payload_dict() 의 초대 연결은 DB를 고친다 — 응답 전에 남긴다
        save(conn)
        return jsonify(data)
    finally:
        conn.close()

@app.post("/api/trip")
def api_trip():
    if role_refused():
        return jsonify(ok=False, message="보기 전용이라 저장할 수 없어요."), 403
    body = request.get_json(silent=True)
    if not isinstance(body, dict):
        return jsonify(ok=False, message="요청을 이해하지 못했어요."), 400
    action = clean_text(body.get("action"), 10) or "update"
    raw = body.get("trip") if isinstance(body.get("trip"), dict) else {}
    conn = connect()
    try:
        ensure_seed(conn)
        ident = identity(conn)
        created_id = None
        conn.execute("BEGIN IMMEDIATE")
        try:
            if action == "create":
                if not ident["uid"]:
                    conn.execute("ROLLBACK")
                    return jsonify(ok=False, message="보기 전용이라 여행을 만들 수 없어요."), 403
                doc = new_trip_doc(raw, time.time())
                # 새 여행은 늘 '🔒 나만 보기'로 시작한다 (공유는 만든 사람이 직접 켜야 한다)
                conn.execute(
                    "INSERT INTO trips(id,doc,updated_at,owner_id,visibility,share_code)"
                    " VALUES(?,?,?,?,'private','')",
                    (doc["id"], json.dumps(doc, ensure_ascii=False), doc["updated_at"], ident["uid"]),
                )
                created_id = doc["id"]
            elif action == "delete":
                # 지우기는 만든 사람만 — 동행자가 남의 여행을 통째로 지우지 않는다
                target = clean_text(raw.get("id"), 40)
                row = trip_row(conn, target)
                if not row:
                    conn.execute("ROLLBACK")
                    return jsonify(ok=False, message="여행을 찾지 못했어요."), 404
                if (row[1] or "") != ident["uid"] or not ident["uid"]:
                    conn.execute("ROLLBACK")
                    return jsonify(ok=False, message="여행을 만든 사람만 지울 수 있어요."), 403
                conn.execute("DELETE FROM trips WHERE id=?", (target,))
                conn.execute("DELETE FROM trip_members WHERE trip_id=?", (target,))
            else:
                target = clean_text(raw.get("id"), 40)
                ok, refused = guard_write(conn, target, ident)
                if not ok:
                    conn.execute("ROLLBACK")
                    return refused
                row = conn.execute("SELECT doc FROM trips WHERE id=?", (target,)).fetchone()
                if not row:
                    conn.execute("ROLLBACK")
                    return jsonify(ok=False, message="여행을 찾지 못했어요."), 404
                doc = json.loads(row[0])
                clean_trip_fields(doc, raw)
                doc["updated_at"] = time.time()
                conn.execute(
                    "UPDATE trips SET doc=?, updated_at=? WHERE id=?",
                    (json.dumps(doc, ensure_ascii=False), doc["updated_at"], doc["id"]),
                )
            bump_rev(conn)
            conn.execute("COMMIT")
        except Exception:
            conn.execute("ROLLBACK")
            raise
        return payload(conn, created_id)
    finally:
        conn.close()

@app.post("/api/prep")
def api_prep():
    """해외여행 준비 항목(유심·보험)의 상태·업체·금액·메모를 저장한다."""
    if role_refused():
        return jsonify(ok=False, message="보기 전용이라 저장할 수 없어요."), 403
    body = request.get_json(silent=True)
    if not isinstance(body, dict):
        return jsonify(ok=False, message="요청을 이해하지 못했어요."), 400
    trip_id = clean_text(body.get("trip_id"), 40)
    raw = body.get("item") if isinstance(body.get("item"), dict) else body
    key = clean_text(raw.get("key"), 12)
    if key not in PREP_KEYS:
        return jsonify(ok=False, message="알 수 없는 준비 항목이에요."), 400
    conn = connect()
    try:
        ensure_seed(conn)
        ok, refused = guard_write(conn, trip_id, identity(conn))
        if not ok:
            return refused
        conn.execute("BEGIN IMMEDIATE")
        try:
            row = conn.execute("SELECT doc FROM trips WHERE id=?", (trip_id,)).fetchone()
            if not row:
                conn.execute("ROLLBACK")
                return jsonify(ok=False, message="여행을 찾지 못했어요."), 404
            doc = json.loads(row[0])
            prep = doc.get("prep") if isinstance(doc.get("prep"), dict) else {}
            prep[key] = clean_prep_item(raw, prep.get(key))
            doc["prep"] = prep
            doc["updated_at"] = time.time()
            conn.execute(
                "UPDATE trips SET doc=?, updated_at=? WHERE id=?",
                (json.dumps(doc, ensure_ascii=False), doc["updated_at"], doc["id"]),
            )
            bump_rev(conn)
            conn.execute("COMMIT")
        except Exception:
            conn.execute("ROLLBACK")
            raise
        return payload(conn)
    finally:
        conn.close()

@app.post("/api/entry")
def api_entry():
    if role_refused():
        return jsonify(ok=False, message="보기 전용이라 저장할 수 없어요."), 403
    body = request.get_json(silent=True)
    if not isinstance(body, dict):
        return jsonify(ok=False, message="요청을 이해하지 못했어요."), 400

    kind = clean_text(body.get("kind"), 10)
    if kind not in FIELDS:
        return jsonify(ok=False, message="알 수 없는 항목이에요."), 400
    action = clean_text(body.get("action"), 10) or "add"
    trip_id = clean_text(body.get("trip_id"), 40)
    raw = body.get("entry") if isinstance(body.get("entry"), dict) else {}

    conn = connect()
    try:
        ensure_seed(conn)
        ok, refused = guard_write(conn, trip_id, identity(conn))
        if not ok:
            return refused
        conn.execute("BEGIN IMMEDIATE")
        try:
            row = conn.execute("SELECT doc FROM trips WHERE id=?", (trip_id,)).fetchone()
            if not row:
                conn.execute("ROLLBACK")
                return jsonify(ok=False, message="여행을 찾지 못했어요."), 404
            doc = json.loads(row[0])
            entries = doc.setdefault("entries", [])

            if action == "delete":
                target = clean_text(raw.get("id"), 40)
                linked = ""
                for e in entries:
                    if e.get("id") == target and e.get("kind") == kind:
                        linked = e.get("expense_id") or ""
                doc["entries"] = [
                    e for e in entries if not (e.get("id") == target and e.get("kind") == kind)
                ]
                # 교통·항공권·숙소를 지우면 그것으로 만들어진 정산 금액도 함께 뺀다
                if linked:
                    doc["entries"] = [
                        e for e in doc["entries"]
                        if not (e.get("kind") == "expense" and e.get("id") == linked)
                    ]
            elif action == "update":
                target = clean_text(raw.get("id"), 40)
                found = False
                for e in entries:
                    if e.get("id") == target and e.get("kind") == kind:
                        stamp = e.get("created_at")
                        clean = clean_entry(kind, raw, e)
                        clean["id"] = target
                        clean["kind"] = kind
                        clean["created_at"] = stamp
                        e.clear()
                        e.update(clean)
                        found = True
                        break
                if not found:
                    conn.execute("ROLLBACK")
                    return jsonify(ok=False, message="항목을 찾지 못했어요."), 404
            else:
                if len(entries) >= MAX_ENTRIES:
                    conn.execute("ROLLBACK")
                    return jsonify(ok=False, message="항목이 너무 많아요."), 413
                clean = clean_entry(kind, raw)
                clean["id"] = "e" + uuid.uuid4().hex[:10]
                clean["kind"] = kind
                clean["created_at"] = round(time.time(), 3)
                entries.append(clean)

            doc["updated_at"] = time.time()
            blob = json.dumps(doc, ensure_ascii=False)
            if len(blob.encode("utf-8")) > MAX_TRIP_BYTES:
                conn.execute("ROLLBACK")
                return jsonify(ok=False, message="여행 기록이 너무 커요."), 413
            conn.execute(
                "UPDATE trips SET doc=?, updated_at=? WHERE id=?",
                (blob, doc["updated_at"], trip_id),
            )
            bump_rev(conn)
            conn.execute("COMMIT")
        except Exception:
            conn.execute("ROLLBACK")
            raise
        return payload(conn)
    finally:
        conn.close()

# ------------------------------------------------------------------- reflect

REFLECT_LABEL = {"transfer": "교통", "flight": "항공권", "stay": "숙소"}

def reflect_value(doc, entry, kind):
    """항목에 적힌 금액을 정산(expense) 한 줄로 바꿀 때 쓸 값들을 계산한다."""
    if kind == "transfer":
        subtotal = transfer_subtotal(entry)
        cur = entry.get("cur") or "KRW"
        team = entry.get("team") or "A"
        payer = entry.get("payer") or ("B" if team == "B" else "A")
        scope = entry.get("scope") or (team if team in ("A", "B") else "ALL")
        date = entry.get("date") or doc.get("start_date") or ""
        # 집↔공항은 '공항 이동', 공항↔시내·현지 이동은 '여행지 교통비'로 들어간다
        home = (entry.get("leg") or "home") == "home"
        label = "공항 이동" if home else "여행지 교통"
        title = (label + " · " + (entry.get("route") or "교통"))[:50]
        memo = "자동 반영"
        cat = "airport_transfer" if home else "local_transport"
    elif kind == "flight":
        subtotal = float(entry.get("amount") or 0)
        cur = entry.get("cur") or "KRW"
        team = entry.get("team") or "ALL"
        payer = entry.get("payer") or ("B" if team == "B" else "A")
        scope = entry.get("scope") or (team if team in ("A", "B") else "ALL")
        date = entry.get("date") or doc.get("start_date") or ""
        bits = " ".join(x for x in [entry.get("carrier"), entry.get("no")] if x).strip()
        route = ((entry.get("from") or "") + "→" + (entry.get("to") or "")).strip("→")
        title = (bits or route or "항공권")[:50]
        memo = "자동 반영"
        cat = "flight"
    else:
        subtotal = float(entry.get("amount") or 0)
        cur = entry.get("cur") or "KRW"
        payer = entry.get("payer") or "A"
        scope = entry.get("scope") or "ALL"
        date = entry.get("check_in") or doc.get("start_date") or ""
        title = (entry.get("hotel") or "숙소")[:50]
        nights = int(entry.get("nights") or 0) or date_nights(
            entry.get("check_in"), entry.get("check_out")
        )
        memo = ("%d박 · 자동 반영" % nights) if nights else "자동 반영"
        cat = "lodging"
    return subtotal, cur, payer, scope, date, title, memo, cat

def reflect_into(doc, entry, kind):
    """항목의 금액을 연결된 비용으로 만들거나, 이미 만든 비용을 최신 값으로 고친다."""
    subtotal, cur, payer, scope, date, title, memo, cat = reflect_value(doc, entry, kind)
    if subtotal <= 0:
        raise ValueError("금액을 먼저 넣어 주세요.")
    rate = float(doc.get("rate") or 8.23)
    amount = int(round(subtotal * rate)) if cur == "JPY" else int(round(subtotal))
    entries = doc.setdefault("entries", [])
    expense = None
    for e in entries:
        if e.get("kind") == "expense" and e.get("id") == entry.get("expense_id"):
            expense = e
            break
    if expense is None:
        expense = {
            "id": "e" + uuid.uuid4().hex[:10],
            "kind": "expense",
            "created_at": round(time.time(), 3),
        }
        entries.append(expense)
    entry["expense_id"] = expense["id"]
    expense.update({
        "title": title, "amount": amount, "cur": "KRW",
        "payer": payer, "scope": scope,
        "date": date or expense.get("date", ""), "memo": memo, "cat": cat,
    })
    return expense, amount, subtotal, cur

def _reflect_route(kind_default=None):
    if role_refused():
        return jsonify(ok=False, message="보기 전용이라 저장할 수 없어요."), 403
    body = request.get_json(silent=True)
    if not isinstance(body, dict):
        return jsonify(ok=False, message="요청을 이해하지 못했어요."), 400
    kind = clean_text(body.get("kind"), 10) or (kind_default or "")
    if kind not in REFLECT_LABEL:
        return jsonify(ok=False, message="알 수 없는 항목이에요."), 400
    trip_id = clean_text(body.get("trip_id"), 40)
    entry_id = clean_text(body.get("entry_id"), 40)

    conn = connect()
    try:
        ensure_seed(conn)
        ok, refused = guard_write(conn, trip_id, identity(conn))
        if not ok:
            return refused
        conn.execute("BEGIN IMMEDIATE")
        try:
            row = conn.execute("SELECT doc FROM trips WHERE id=?", (trip_id,)).fetchone()
            if not row:
                conn.execute("ROLLBACK")
                return jsonify(ok=False, message="여행을 찾지 못했어요."), 404
            doc = json.loads(row[0])
            entries = doc.setdefault("entries", [])
            entry = None
            for e in entries:
                    entry = e
                    break
            if entry is None:
                conn.execute("ROLLBACK")
                return jsonify(
                    ok=False, message=REFLECT_LABEL[kind] + " 항목을 찾지 못했어요."
                ), 404
            try:
                expense, amount, subtotal, cur = reflect_into(doc, entry, kind)
            except ValueError as err:
                conn.execute("ROLLBACK")
                return jsonify(ok=False, message=str(err)), 400

            doc["updated_at"] = time.time()
            blob = json.dumps(doc, ensure_ascii=False)
            if len(blob.encode("utf-8")) > MAX_TRIP_BYTES:
                conn.execute("ROLLBACK")
                return jsonify(ok=False, message="여행 기록이 너무 커요."), 413
            conn.execute(
                "UPDATE trips SET doc=?, updated_at=? WHERE id=?",
                (blob, doc["updated_at"], trip_id),
            )
            bump_rev(conn)
            conn.execute("COMMIT")
        except Exception:
            conn.execute("ROLLBACK")
            raise
        data = payload_dict(conn)
        data["reflected"] = {
            "entry_id": entry_id,
            "kind": kind,
            "expense_id": entry.get("expense_id"),
            "amount": amount,
            "subtotal": int(round(subtotal)),
            "cur": cur,
            "cat": expense.get("cat"),
            "title": expense.get("title"),
        }
        return jsonify(data)
    finally:
        conn.close()

@app.post("/api/reflect")
def api_reflect():
    """교통·항공권·숙소 금액을 비용 정산에 반영한다."""
    return _reflect_route()

@app.post("/api/transfer")
def api_transfer_reflect():
    """예전 화면 호환: 공항 이동 소계를 비용으로 반영한다."""
    return _reflect_route("transfer")

@app.get("/api/health")
def api_health():
    return jsonify(ok=True, version=VERSION)

# ------------------------------------------------------- 공항 이동 계산기(r9)

def parse_stamp(text):
    """'YYYY-MM-DDTHH:MM' 글자를 datetime 으로. 모자라면 None."""
    body = clean_text(text, 19).replace("T", " ")
    for fmt in ("%Y-%m-%d %H:%M:%S", "%Y-%m-%d %H:%M"):
        try:
            return datetime.datetime.strptime(body[:19], fmt)
        except ValueError:
            continue
    return None

def parking_minutes(in_at, out_at):
    start, end = parse_stamp(in_at), parse_stamp(out_at)
    if not start or not end or end <= start:
        return 0
    return min(int((end - start).total_seconds() // 60), 60 * 24 * 31)

def parking_breakdown(minutes, park_kind):
    """인천공항 주차 요금 계산 — 일 단위는 일 최대 요금, 남은 시간은 시간·구간 요금."""
    kind = park_kind if park_kind in AIRPORT_PARKING else "long"
    spec = AIRPORT_PARKING[kind]
    days, rest = divmod(max(0, int(minutes)), 1440)
    if kind == "short":
        part = spec["base_fee"] if rest else 0
        if rest > spec["base_min"]:
            extra_steps = -(-(rest - spec["base_min"]) // spec["step_min"])
            part += extra_steps * spec["step_fee"]
        per_day = spec["day_max"]
    else:
        part = -(-rest // 60) * spec["hour_fee"]
        per_day = spec["day_max"]
    gross = days * per_day + min(part, spec["day_max"])
    return {"kind": kind, "minutes": minutes, "days": days, "rest_min": rest, "gross": int(gross)}

def airport_car_calc(raw):
    """자차 모드: 주차일수·시간으로 주차비를 내고 차량 할인을 빼고 통행료를 더한다."""
    airport = clean_text(raw.get("airport"), 8) or "ICN_T2"
    if airport not in AIRPORT_NAMES:
        airport = "ICN_T2"
    park_kind = clean_text(raw.get("park_kind"), 6) or "long"
    if park_kind not in AIRPORT_PARKING:
        park_kind = "long"
    vehicle = clean_text(raw.get("vehicle"), 10) or "normal"
    if vehicle not in VEHICLE_DISCOUNT:
        vehicle = "normal"
    in_at = clean_text(raw.get("in_at"), 16)
    out_at = clean_text(raw.get("out_at"), 16)
    minutes = parking_minutes(in_at, out_at)
    base = parking_breakdown(minutes, park_kind)
    pct = VEHICLE_DISCOUNT[vehicle]
    discount = int(round(base["gross"] * pct / 100.0))
    park_fee = base["gross"] - discount
    toll = int(round(clean_num(raw.get("toll"), 0, 100_000_000, 0) or 0))
    return {
        "mode": "car", "airport": airport, "airport_name": AIRPORT_NAMES[airport],
        "park_kind": park_kind, "vehicle": vehicle, "discount_pct": pct,
        "in_at": in_at, "out_at": out_at, "minutes": minutes,
        "days": base["days"], "rest_min": base["rest_min"],
        "gross": base["gross"], "discount": discount, "park_fee": park_fee,
        "toll": toll, "total": park_fee + toll,
    }

def airport_note_of(calc):
    """카드에 보일 한 줄 (40자 안)."""
    if calc.get("mode") == "car":
        kind = "장기주차" if calc["park_kind"] == "long" else "단기주차"
        bits = [kind, "%d일 %d시간" % (calc["days"], int(round(calc["rest_min"] / 60.0)))]
        if calc["discount_pct"]:
            bits.append("%s %d%% 감면" % (VEHICLE_LABEL[calc["vehicle"]], calc["discount_pct"]))
        if calc["toll"]:
            bits.append("통행료 포함")
        return " · ".join(bits)[:40]
    return (calc.get("note") or "")[:40]

def airport_route_of(calc, origin):
    if calc.get("mode") == "car":
        return ((origin or "출발지") + " ↔ " + calc["airport_name"] + " (자차)")[:40]
    return (calc.get("route") or "공항 이동")[:40]

@app.post("/api/airport")
def api_airport():
    """공항 이동 계산 결과를 이동 항목으로 저장하고 '공항 이동 / 여행지 교통' 비용에 바로 반영한다."""
    if role_refused():
        return jsonify(ok=False, message="보기 전용이라 저장할 수 없어요."), 403
    body = request.get_json(silent=True)
    if not isinstance(body, dict):
        return jsonify(ok=False, message="요청을 이해하지 못했어요."), 400
    trip_id = clean_text(body.get("trip_id"), 40)
    raw_car = body.get("car") if isinstance(body.get("car"), dict) else {}
    raw_tr = body.get("transit") if isinstance(body.get("transit"), dict) else {}
    mode = "car" if (clean_text(body.get("mode"), 8) or "car") == "car" else "transit"
    entry_id = clean_text(body.get("entry_id"), 40)
    team = clean_text(body.get("team"), 4) or "A"
    if team not in TEAM_VALUES:
        team = "A"
    scope = clean_text(body.get("scope"), 4) or (team if team in ("A", "B") else "ALL")
    if scope not in SCOPE_VALUES:
        scope = team if team in ("A", "B") else "ALL"

    if mode == "car":
        calc = airport_car_calc(raw_car)
        if not calc["minutes"]:
            return jsonify(ok=False, message="입차·출차 시각을 넣어 주세요."), 400
        entry = {
            "team": team, "leg": "home", "mode": "car", "cur": "KRW",
            "scope": scope, "fare": 0, "travelers": 1, "roundtrip": 1,
            "park_days": calc["days"], "extra": calc["toll"],
            "park_fee": calc["park_fee"], "toll": calc["toll"],
            "discount": calc["discount_pct"], "park_hours": calc["minutes"],
            "airport": calc["airport"], "park_kind": calc["park_kind"],
            "vehicle": calc["vehicle"],
            "in_at": calc["in_at"], "out_at": calc["out_at"],
            "date": calc["in_at"][:10],
        }
        calc["route"] = airport_route_of(calc, clean_text(body.get("origin"), 60))
        entry["route"] = calc["route"]
        entry["note"] = airport_note_of(calc)
    else:
        tr_mode = clean_text(raw_tr.get("mode"), 6) or "bus"
        if tr_mode not in MODE_VALUES:
            tr_mode = "bus"
        leg = clean_text(raw_tr.get("leg"), 6) or "home"
        if leg not in LEG_VALUES:
            leg = "home"
        cur = clean_text(raw_tr.get("cur"), 3) or "KRW"
        if cur not in CUR_VALUES:
            cur = "KRW"
        fare = clean_num(raw_tr.get("fare"), 0, 10_000_000, 0) or 0
        people = int(clean_num(raw_tr.get("travelers"), 1, 20, 1) or 1)
        roundtrip = 1 if bool(raw_tr.get("roundtrip", 1)) else 0
        note = clean_text(raw_tr.get("note"), 40)
        calc = {
            "mode": "transit", "transit_mode": tr_mode, "leg": leg, "cur": cur,
            "fare": fare, "travelers": people, "roundtrip": roundtrip,
            "route": clean_text(raw_tr.get("route"), 40),
            "note": note,
            "total": int(round(transfer_subtotal({
                "mode": tr_mode, "fare": fare, "travelers": people,
                "roundtrip": roundtrip}))),
        }
        entry = {
            "team": team, "leg": leg, "mode": tr_mode, "cur": cur, "scope": scope,
            "route": calc["route"], "fare": fare, "travelers": people,
            "roundtrip": roundtrip, "park_days": 0, "extra": 0, "note": note,
            "date": clean_text(raw_tr.get("date"), 10),
        }
        calc["route"] = airport_route_of(calc, "")

    conn = connect()
    try:
        ensure_seed(conn)
        conn.execute("BEGIN IMMEDIATE")
        try:
            row = conn.execute("SELECT doc FROM trips WHERE id=?", (trip_id,)).fetchone()
            if not row:
                conn.execute("ROLLBACK")
                return jsonify(ok=False, message="여행을 찾지 못했어요."), 404
            doc = json.loads(row[0])
            entries = doc.setdefault("entries", [])
            target = None
            for item in entries:
                if (item.get("kind") == "transfer" and entry_id
                        and item.get("id") == entry_id):
                    target = item
                    break
            clean = clean_entry("transfer", entry, target)
            if target is None:
                if len(entries) >= MAX_ENTRIES:
                    conn.execute("ROLLBACK")
                    return jsonify(ok=False, message="항목이 너무 많아요."), 413
                clean["id"] = "e" + uuid.uuid4().hex[:10]
                clean["kind"] = "transfer"
                clean["created_at"] = round(time.time(), 3)
                entries.append(clean)
                target = clean
            else:
                stamp = target.get("created_at")
                clean["id"] = target["id"]
                clean["kind"] = "transfer"
                clean["created_at"] = stamp
                clean["expense_id"] = target.get("expense_id") or ""
                target.clear()
                target.update(clean)
            try:
                expense, amount, subtotal, cur = reflect_into(doc, target, "transfer")
            except ValueError as err:
                conn.execute("ROLLBACK")
                return jsonify(ok=False, message=str(err)), 400
            doc["updated_at"] = time.time()
            blob = json.dumps(doc, ensure_ascii=False)
            if len(blob.encode("utf-8")) > MAX_TRIP_BYTES:
                conn.execute("ROLLBACK")
                return jsonify(ok=False, message="여행 기록이 너무 커요."), 413
            conn.execute(
                "UPDATE trips SET doc=?, updated_at=? WHERE id=?",
                (blob, doc["updated_at"], trip_id),
            )
            bump_rev(conn)
            conn.execute("COMMIT")
        except Exception:
            conn.execute("ROLLBACK")
            raise
        data = payload_dict(conn)
        data["calc"] = calc
        data["reflected"] = {
            "entry_id": target["id"], "expense_id": target.get("expense_id"),
            "amount": amount, "subtotal": int(round(subtotal)), "cur": cur,
            "cat": expense.get("cat"), "title": expense.get("title"),
        }
        return jsonify(data)
    finally:
        conn.close()

# --------------------------------------------- 사람마다 다른 값(user_prefs)

PREFS_OWNER_ORIGIN = SAMPLE_ORIGIN  # 만든 사람도 처음에는 공용 예시(서울역)로 시작한다
PREFS_KEYS = ("start_place", "mode", "airport", "park_kind", "vehicle", "toll",
              "transit_preset", "team", "travelers", "roundtrip")

def prefs_clean(raw, base=None):
    """아는 키만, 모양에 맞게 다듬는다. 모르는 값은 기존 값을 그대로 둔다."""
    raw = raw if isinstance(raw, dict) else {}
    out = dict(base or {})
    if "start_place" in raw:
        out["start_place"] = clean_text(raw.get("start_place"), 60)
    if "mode" in raw:
        out["mode"] = "transit" if clean_text(raw.get("mode"), 8) == "transit" else "car"
    if "airport" in raw:
        airport = clean_text(raw.get("airport"), 8)
        out["airport"] = airport if airport in AIRPORT_NAMES else "ICN_T2"
    if "park_kind" in raw:
        kind = clean_text(raw.get("park_kind"), 6)
        out["park_kind"] = kind if kind in AIRPORT_PARKING else "long"
    if "vehicle" in raw:
        vehicle = clean_text(raw.get("vehicle"), 10)
        out["vehicle"] = vehicle if vehicle in VEHICLE_DISCOUNT else "normal"
    if "toll" in raw:
        out["toll"] = int(round(clean_num(raw.get("toll"), 0, 100_000_000, 0) or 0))
    if "transit_preset" in raw:
        out["transit_preset"] = clean_text(raw.get("transit_preset"), 30)
    if "team" in raw:
        team = clean_text(raw.get("team"), 4)
        out["team"] = team if team in TEAM_VALUES else "A"
    if "travelers" in raw:
        out["travelers"] = int(clean_num(raw.get("travelers"), 1, 20, 1) or 1)
    if "roundtrip" in raw:
        out["roundtrip"] = 1 if bool(raw.get("roundtrip")) else 0
    return {k: out[k] for k in PREFS_KEYS if k in out}

def prefs_read(conn, user_id, role, trip=None):
    """그 사람의 값. 없으면 만든 사람(owner)만 공용 예시 출발지(서울역)로 시작한다."""
    row = None
    if user_id:
        row = conn.execute(
            "SELECT prefs FROM user_prefs WHERE user_id=?", (user_id,)
        ).fetchone()
    base = {}
    if row:
        try:
            base = json.loads(row[0])
        except (TypeError, ValueError):
            base = {}
    if not isinstance(base, dict):
        base = {}
    seeded = False
    if "start_place" not in base and role == "owner":
        base = dict(base)
        base["start_place"] = PREFS_OWNER_ORIGIN
        seeded = True
    if "start_place" in base and not base.get("start_place") and role == "owner":
        base["start_place"] = PREFS_OWNER_ORIGIN
        seeded = True
    return prefs_clean(base), seeded

@app.get("/api/prefs")
def api_prefs_get():
    """지금 접속한 사람의 시작 위치·계산기 설정."""
    user_id = clean_text(request.headers.get("X-User"), 80)
    role = caller_role()
    conn = connect()
    try:
        ensure_seed(conn)
        prefs, seeded = prefs_read(conn, user_id, role)
        return jsonify(ok=True, version=VERSION, user_id=user_id, role=role,
                       prefs=prefs, seeded=seeded)
    finally:
        conn.close()

@app.post("/api/prefs")
def api_prefs_post():
    """시작 위치·계산기 설정을 그 사람 몫으로 저장한다."""
    if role_refused():
        return jsonify(ok=False, message="보기 전용이라 저장할 수 없어요."), 403
    body = request.get_json(silent=True)
    if not isinstance(body, dict):
        return jsonify(ok=False, message="요청을 이해하지 못했어요."), 400
    raw = body.get("prefs") if isinstance(body.get("prefs"), dict) else body
    user_id = clean_text(request.headers.get("X-User"), 80)
    if not user_id:
        # 헤더가 없으면(앱 밖 호출) 보낸 값 그대로 돌려주기만 하고 저장하지 않는다
        return jsonify(ok=True, version=VERSION, user_id="", role=caller_role(),
                       prefs=prefs_clean(raw), seeded=False, saved=False)
    conn = connect()
    try:
        ensure_seed(conn)
        conn.execute("BEGIN IMMEDIATE")
        try:
            row = conn.execute(
                "SELECT prefs FROM user_prefs WHERE user_id=?", (user_id,)
            ).fetchone()
            base = {}
            if row:
                try:
                    base = json.loads(row[0])
                except (TypeError, ValueError):
                    base = {}
            prefs = prefs_clean(raw, base if isinstance(base, dict) else {})
            conn.execute(
                "INSERT INTO user_prefs(user_id,prefs,updated_at) VALUES(?,?,?) "
                "ON CONFLICT(user_id) DO UPDATE SET prefs=excluded.prefs, "
                "updated_at=excluded.updated_at",
                (user_id, json.dumps(prefs, ensure_ascii=False), time.time()),
            )
            conn.execute("COMMIT")
        except Exception:
            conn.execute("ROLLBACK")
            raise
        return jsonify(ok=True, version=VERSION, user_id=user_id, role=caller_role(),
                       prefs=prefs, seeded=False, saved=True)
    finally:
        conn.close()

@app.get("/api/locate")
def api_locate():
    """좌표를 주소로 바꿔 본다(대중교통 출발지 채우기). 안 되면 좌표 그대로 돌려준다."""
    try:
        lat = float(request.args.get("lat"))
        lng = float(request.args.get("lng"))
    except (TypeError, ValueError):
        return jsonify(ok=False, message="좌표를 확인해 주세요."), 400
    if lat != lat or lng != lng or not (-90 <= lat <= 90) or not (-180 <= lng <= 180):
        return jsonify(ok=False, message="좌표를 확인해 주세요."), 400
    fallback = "현재 위치 %.4f, %.4f" % (lat, lng)
    key = "geo:%.3f,%.3f" % (lat, lng)
    conn = connect()
    try:
        row = conn.execute("SELECT v FROM kv WHERE k=?", (key,)).fetchone()
        if row and row[0]:
            return jsonify(ok=True, version=VERSION, place=row[0], source="cache")
    finally:
        conn.close()
    place = ""
    try:
        import requests
        res = requests.get(
            "https://nominatim.openstreetmap.org/reverse",
            params={"format": "jsonv2", "lat": "%.6f" % lat, "lon": "%.6f" % lng,
                    "accept-language": "ko", "zoom": "16"},
            headers={"User-Agent": "pickle-travel-planner/9 (mini-app)"}, timeout=3.5,
        )
        if res.ok:
            addr = (res.json() or {}).get("address") or {}
            bits = [addr.get(k) for k in ("city", "province", "state", "city_district",
                                          "county", "suburb", "quarter", "neighbourhood",
                                          "village", "town", "road")]
            seen, picked = set(), []
            for bit in bits:
                bit = clean_text(bit, 30)
                if not bit:
                    continue
                norm = re.sub(r"[0-9]", "", bit)
                if norm in seen:
                    continue
                if any(bit in other or other in bit or
                       norm in re.sub(r"[0-9]", "", other) for other in picked):
                    continue
                seen.add(norm)
                picked.append(bit)
            place = " ".join(picked[:4])[:60]
    except Exception:  # noqa: BLE001  (인터넷이 막혀도 좌표로 채운다)
        place = ""
    if not place:
        return jsonify(ok=True, version=VERSION, place=fallback, source="coord")
    conn = connect()
    try:
        conn.execute("INSERT OR REPLACE INTO kv(k,v) VALUES(?,?)", (key, place))
    finally:
        conn.close()
    return jsonify(ok=True, version=VERSION, place=place, source="osm")

# ----------------------------------------------------------- 저장 위치(지도)

def trip_exists(conn, trip_id):
    return bool(conn.execute("SELECT 1 FROM trips WHERE id=?", (trip_id,)).fetchone())

def clear_place_links(doc, place_id):
    """위치를 지우면 그 위치를 가리키던 일정·숙소의 연결도 함께 빼 준다."""
    changed = False
    for entry in doc.get("entries", []):
        if entry.get("place_id") == place_id:
            entry["place_id"] = ""
            changed = True
    return changed

def save_trip_doc(conn, doc):
    doc["updated_at"] = time.time()
    blob = json.dumps(doc, ensure_ascii=False)
    if len(blob.encode("utf-8")) > MAX_TRIP_BYTES:
        raise ValueError("여행 기록이 너무 커요.")
    conn.execute(
        "UPDATE trips SET doc=?, updated_at=? WHERE id=?",
        (blob, doc["updated_at"], doc["id"]),
    )

@app.get("/api/places")
def api_places_list():
    """저장한 위치 목록. ?trip_id=… 로 한 여행만. 내가 볼 수 있는 여행 것만 준다."""
    trip_id = clean_text(request.args.get("trip_id"), 40)
    conn = connect()
    try:
        ensure_seed(conn)
        ident = identity(conn)
        allowed = accessible_trip_ids(conn, ident)
        ok, refused = guard_read(conn, trip_id, ident)
        if not ok:
            return refused
        return jsonify(
            ok=True, version=VERSION, rev=current_rev(conn),
            places=[p for p in places_all(conn, trip_id) if p["trip_id"] in allowed],
        )
    finally:
        conn.close()

@app.post("/api/places")
def api_places_save():
    """저장 위치 추가·수정·삭제 (action: add | update | delete)."""
    if role_refused():
        return jsonify(ok=False, message="보기 전용이라 저장할 수 없어요."), 403
    body = request.get_json(silent=True)
    if not isinstance(body, dict):
        return jsonify(ok=False, message="요청을 이해하지 못했어요."), 400
    action = clean_text(body.get("action"), 10) or "add"
    if action not in ("add", "update", "delete"):
        return jsonify(ok=False, message="알 수 없는 요청이에요."), 400
    trip_id = clean_text(body.get("trip_id"), 40)
    raw = body.get("place") if isinstance(body.get("place"), dict) else {}
    wanted_id = clean_text(raw.get("id"), 40)
    link_plan_id = clean_text(body.get("link_plan_id") or raw.get("plan_id"), 40)

    conn = connect()
    try:
        ensure_seed(conn)
        ident = identity(conn)
        conn.execute("BEGIN IMMEDIATE")
        try:
            target_id = wanted_id
            if action == "delete":
                if not wanted_id:
                    conn.execute("ROLLBACK")
                    return jsonify(ok=False, message="지울 위치를 찾지 못했어요."), 404
                row = conn.execute(
                    "SELECT trip_id FROM places WHERE id=?", (wanted_id,)
                ).fetchone()
                if not row or (trip_id and row[0] != trip_id):
                    conn.execute("ROLLBACK")
                    return jsonify(ok=False, message="위치를 찾지 못했어요."), 404
                ok, refused = guard_write(conn, row[0], ident)
                if not ok:
                    conn.execute("ROLLBACK")
                    return refused
                conn.execute("DELETE FROM places WHERE id=?", (wanted_id,))
                doc_row = conn.execute(
                    "SELECT doc FROM trips WHERE id=?", (row[0],)
                ).fetchone()
                if doc_row:
                    doc = json.loads(doc_row[0])
                    if clear_place_links(doc, wanted_id):
                        save_trip_doc(conn, doc)
                bump_rev(conn)
                conn.execute("COMMIT")
                data = payload_dict(conn)
                data["deleted_id"] = wanted_id
                return jsonify(data)

            if not trip_id or not trip_exists(conn, trip_id):
                conn.execute("ROLLBACK")
                return jsonify(ok=False, message="여행을 찾지 못했어요."), 404
            ok, refused = guard_write(conn, trip_id, ident)
            if not ok:
                conn.execute("ROLLBACK")
                return refused

            if action == "update":
                row = conn.execute(
                    "SELECT " + ",".join(PLACE_COLUMNS) + " FROM places WHERE id=?",
                    (wanted_id,),
                ).fetchone()
                if not row or row[1] != trip_id:
                    conn.execute("ROLLBACK")
                    return jsonify(ok=False, message="위치를 찾지 못했어요."), 404
                base = place_dict(row)
                clean = clean_place(raw, base)
                conn.execute(
                    "UPDATE places SET name=?, category=?, address=?, lat=?, lng=?,"
                    " maps_url=?, memo=?, day_label=?, updated_at=? WHERE id=?",
                    (
                        clean["name"], clean["category"], clean["address"], clean["lat"],
                        clean["lng"], clean["maps_url"], clean["memo"], clean["day_label"],
                        time.time(), target_id,
                    ),
                )
            else:
                count = conn.execute(
                    "SELECT COUNT(*) FROM places WHERE trip_id=?", (trip_id,)
                ).fetchone()
                if count and count[0] >= PLACES_PER_TRIP_MAX:
                    conn.execute("ROLLBACK")
                    return jsonify(ok=False, message="위치가 너무 많아요."), 413
                clean = clean_place(raw)
                target_id = "p" + uuid.uuid4().hex[:10]
                now = time.time()
                conn.execute(
                    "INSERT INTO places(" + ",".join(PLACE_COLUMNS) + ")"
                    " VALUES(" + ",".join("?" * len(PLACE_COLUMNS)) + ")",
                    (
                        target_id, trip_id, clean["name"], clean["category"],
                        clean["address"], clean["lat"], clean["lng"], clean["maps_url"],
                        clean["memo"], clean["day_label"], now, now,
                    ),
                )

            # 일정 연결: 고른 일정 항목에 이 위치를 붙인다
            if link_plan_id:
                doc_row = conn.execute(
                    "SELECT doc FROM trips WHERE id=?", (trip_id,)
                ).fetchone()
                if doc_row:
                    doc = json.loads(doc_row[0])
                    hit = False
                    for entry in doc.get("entries", []):
                        if entry.get("kind") == "plan" and entry.get("id") == link_plan_id:
                            entry["place_id"] = target_id
                            hit = True
                            break
                    if hit:
                        save_trip_doc(conn, doc)

            bump_rev(conn)
            conn.execute("COMMIT")
        except ValueError as err:
            conn.execute("ROLLBACK")
            return jsonify(ok=False, message=str(err)), 413
        except Exception:
            conn.execute("ROLLBACK")
            raise
        data = payload_dict(conn)
        data["place_id"] = target_id
        return jsonify(data)
    finally:
        conn.close()

@app.delete("/api/places/<place_id>")
def api_places_delete(place_id):
    """저장 위치 하나를 지운다."""
    if role_refused():
        return jsonify(ok=False, message="보기 전용이라 저장할 수 없어요."), 403
    target = clean_text(place_id, 40)
    conn = connect()
    try:
        ensure_seed(conn)
        ident = identity(conn)
        conn.execute("BEGIN IMMEDIATE")
        try:
            row = conn.execute("SELECT trip_id FROM places WHERE id=?", (target,)).fetchone()
            if not row:
                conn.execute("ROLLBACK")
                return jsonify(ok=False, message="위치를 찾지 못했어요."), 404
            ok, refused = guard_write(conn, row[0], ident)
            if not ok:
                conn.execute("ROLLBACK")
                return refused
            conn.execute("DELETE FROM places WHERE id=?", (target,))
            doc_row = conn.execute("SELECT doc FROM trips WHERE id=?", (row[0],)).fetchone()
            if doc_row:
                doc = json.loads(doc_row[0])
                if clear_place_links(doc, target):
                    save_trip_doc(conn, doc)
            bump_rev(conn)
            conn.execute("COMMIT")
        except Exception:
            conn.execute("ROLLBACK")
            raise
        data = payload_dict(conn)
        data["deleted_id"] = target
        return jsonify(data)
    finally:
        conn.close()

@app.post("/api/places/parse-url")
def api_places_parse_url():
    """붙여 넣은 구글 지도 링크·좌표 글에서 위도·경도를 읽어 준다 (화면과 같은 규칙)."""
    body = request.get_json(silent=True)
    text = clean_text((body or {}).get("text") if isinstance(body, dict) else "", 600)
    lat, lng = parse_coords(text)
    short = bool(re.search(r"(maps\.app\.goo\.gl|goo\.gl/maps|g\.co/kgs)", text))
    return jsonify(
        ok=True, version=VERSION, lat=lat, lng=lng,
        maps_url=google_maps_url(lat, lng) if lat is not None else "",
        short_link=short,
    )

# ----------------------------------------------------------- 숙소 후보(비교)

def candidate_row(conn, candidate_id):
    return conn.execute(
        "SELECT " + ",".join(LODGING_COLUMNS) + " FROM lodging_candidates WHERE id=?",
        (candidate_id,),
    ).fetchone()

@app.get("/api/lodging-candidates")
def api_lodging_list():
    """숙소 후보 목록. ?trip_id=… 로 한 여행만. 내가 볼 수 있는 여행 것만 준다."""
    trip_id = clean_text(request.args.get("trip_id"), 40)
    conn = connect()
    try:
        ensure_seed(conn)
        ident = identity(conn)
        allowed = accessible_trip_ids(conn, ident)
        ok, refused = guard_read(conn, trip_id, ident)
        if not ok:
            return refused
        return jsonify(
            ok=True, version=VERSION, rev=current_rev(conn),
            lodging_candidates=[c for c in lodging_all(conn, trip_id) if c["trip_id"] in allowed],
            deleted_candidates=[
                c for c in lodging_all(conn, trip_id, deleted=True) if c["trip_id"] in allowed
            ],
        )
    finally:
        conn.close()

@app.post("/api/lodging-candidates")
def api_lodging_save():
    """숙소 후보 추가·수정·삭제 (action: add | update | delete)."""
    if role_refused():
        return jsonify(ok=False, message="보기 전용이라 저장할 수 없어요."), 403
    body = request.get_json(silent=True)
    if not isinstance(body, dict):
        return jsonify(ok=False, message="요청을 이해하지 못했어요."), 400
    action = clean_text(body.get("action"), 10) or "add"
    if action not in ("add", "update", "delete"):
        return jsonify(ok=False, message="알 수 없는 요청이에요."), 400
    trip_id = clean_text(body.get("trip_id"), 40)
    raw = body.get("candidate") if isinstance(body.get("candidate"), dict) else {}
    raw = dict(raw)
    wanted_id = clean_text(raw.get("id"), 40)

    conn = connect()
    try:
        ensure_seed(conn)
        ident = identity(conn)
        conn.execute("BEGIN IMMEDIATE")
        try:
            target_id = wanted_id
            if action == "delete":
                if not wanted_id:
                    conn.execute("ROLLBACK")
                    return jsonify(ok=False, message="지울 후보를 찾지 못했어요."), 404
                row = conn.execute(
                    "SELECT trip_id FROM lodging_candidates WHERE id=? AND deleted_at IS NULL",
                    (wanted_id,),
                ).fetchone()
                if not row or (trip_id and row[0] != trip_id):
                    conn.execute("ROLLBACK")
                    return jsonify(ok=False, message="숙소 후보를 찾지 못했어요."), 404
                ok, refused = guard_write(conn, row[0], ident)
                if not ok:
                    conn.execute("ROLLBACK")
                    return refused
                # 지우기는 표에서 빼지 않고 deleted_at 만 찍는다 (되돌리기·복구가 언제든 된다).
                # 그 후보로 확정한 숙소·비용 줄은 그대로 두고, 연결도 남겨 복구하면 그대로 잇따라.
                conn.execute(
                    "UPDATE lodging_candidates SET deleted_at=?, updated_at=? WHERE id=?",
                    (time.time(), time.time(), wanted_id),
                )
                bump_rev(conn)
                conn.execute("COMMIT")
                data = payload_dict(conn)
                data["deleted_id"] = wanted_id
                return jsonify(data)

            if not trip_id or not trip_exists(conn, trip_id):
                conn.execute("ROLLBACK")
                return jsonify(ok=False, message="여행을 찾지 못했어요."), 404
            ok, refused = guard_write(conn, trip_id, ident)
            if not ok:
                conn.execute("ROLLBACK")
                return refused

            raw = fill_candidate_place(conn, raw)
            if action == "update":
                row = candidate_row(conn, wanted_id)
                if not row or row[1] != trip_id:
                    conn.execute("ROLLBACK")
                    return jsonify(ok=False, message="숙소 후보를 찾지 못했어요."), 404
                if lodging_dict(row)["deleted"]:
                    conn.execute("ROLLBACK")
                    return jsonify(ok=False, message="삭제된 후보예요. 먼저 복구해 주세요."), 404
                base = lodging_dict(row)
                clean = clean_candidate(raw, base)
                conn.execute(
                    "UPDATE lodging_candidates SET name=?, booking_url=?, location=?,"
                    " place_id=?, lat=?, lng=?, maps_url=?, price=?, currency=?,"
                    " checkin=?, checkout=?, nights=?, status=?, memo=?,"
                    " image_data=?, image_name=?, updated_at=? WHERE id=?",
                    (
                        clean["name"], clean["booking_url"], clean["location"],
                        clean["place_id"], clean["lat"], clean["lng"], clean["maps_url"],
                        clean["price"], clean["currency"], clean["checkin"],
                        clean["checkout"], clean["nights"], clean["status"], clean["memo"],
                        clean["image_data"], clean["image_name"], time.time(), target_id,
                    ),
                )
            else:
                count = conn.execute(
                    "SELECT COUNT(*) FROM lodging_candidates WHERE trip_id=?"
                    " AND deleted_at IS NULL", (trip_id,)
                ).fetchone()
                if count and count[0] >= LODGING_PER_TRIP_MAX:
                    conn.execute("ROLLBACK")
                    return jsonify(ok=False, message="숙소 후보가 너무 많아요."), 413
                clean = clean_candidate(raw)
                target_id = "l" + uuid.uuid4().hex[:10]
                now = time.time()
                conn.execute(
                    "INSERT INTO lodging_candidates(" + ",".join(LODGING_COLUMNS) + ")"
                    " VALUES(" + ",".join("?" * len(LODGING_COLUMNS)) + ")",
                    (
                        target_id, trip_id, clean["name"], clean["booking_url"],
                        clean["location"], clean["place_id"], clean["lat"], clean["lng"],
                        clean["maps_url"], clean["price"], clean["currency"],
                        clean["checkin"], clean["checkout"], clean["nights"],
                        clean["status"], clean["memo"], clean["image_data"],
                        clean["image_name"], now, now, None,
                    ),
                )

            bump_rev(conn)
            conn.execute("COMMIT")
        except ValueError as err:
            conn.execute("ROLLBACK")
            return jsonify(ok=False, message=str(err)), 400
        except Exception:
            conn.execute("ROLLBACK")
            raise
        data = payload_dict(conn)
        data["candidate_id"] = target_id
        return jsonify(data)
    finally:
        conn.close()

@app.delete("/api/lodging-candidates/<candidate_id>")
def api_lodging_delete(candidate_id):
    """숙소 후보 하나를 지운다 — 표에서 빼지 않고 deleted_at 만 찍어 되살릴 수 있게 둔다.

    그 후보로 확정한 숙소·비용 줄은 그대로 두고, 숙소 줄의 후보 연결도 남긴다
    (복구하면 확정했던 그 숙소와 그대로 다시 이어진다).
    """
    if role_refused():
        return jsonify(ok=False, message="보기 전용이라 저장할 수 없어요."), 403
    target = clean_text(candidate_id, 40)
    conn = connect()
    try:
        ensure_seed(conn)
        ident = identity(conn)
        conn.execute("BEGIN IMMEDIATE")
        try:
            row = conn.execute(
                "SELECT trip_id FROM lodging_candidates WHERE id=? AND deleted_at IS NULL",
                (target,),
            ).fetchone()
            if not row:
                conn.execute("ROLLBACK")
                return jsonify(ok=False, message="숙소 후보를 찾지 못했어요."), 404
            ok, refused = guard_write(conn, row[0], ident)
            if not ok:
                conn.execute("ROLLBACK")
                return refused
            now = time.time()
            conn.execute(
                "UPDATE lodging_candidates SET deleted_at=?, updated_at=? WHERE id=?",
                (now, now, target),
            )
            bump_rev(conn)
            conn.execute("COMMIT")
        except Exception:
            conn.execute("ROLLBACK")
            raise
        data = payload_dict(conn)
        data["deleted_id"] = target
        return jsonify(data)
    finally:
        conn.close()

@app.post("/api/lodging-candidates/<candidate_id>/restore")
def api_lodging_restore(candidate_id):
    """지운 숙소 후보를 한 번에 되살린다 (이름·가격·일정·캡처·숙소 연결까지 그대로)."""
    if role_refused():
        return jsonify(ok=False, message="보기 전용이라 저장할 수 없어요."), 403
    target = clean_text(candidate_id, 40)
    conn = connect()
    try:
        ensure_seed(conn)
        ident = identity(conn)
        conn.execute("BEGIN IMMEDIATE")
        try:
            row = conn.execute(
                "SELECT id, deleted_at, trip_id FROM lodging_candidates WHERE id=?", (target,)
            ).fetchone()
            if not row:
                conn.execute("ROLLBACK")
                return jsonify(ok=False, message="되살릴 후보를 찾지 못했어요."), 404
            ok, refused = guard_write(conn, row[2], ident)
            if not ok:
                conn.execute("ROLLBACK")
                return refused
            if row[1] is not None:  # 이미 살아 있으면 그대로 두고 성공으로 답한다
                conn.execute(
                    "UPDATE lodging_candidates SET deleted_at=NULL, updated_at=? WHERE id=?",
                    (time.time(), target),
                )
                bump_rev(conn)
            conn.execute("COMMIT")
        except Exception:
            conn.execute("ROLLBACK")
            raise
        data = payload_dict(conn)
        data["restored_id"] = target
        return jsonify(data)
    finally:
        conn.close()

@app.get("/api/lodging-candidates/<candidate_id>/image")
def api_lodging_image(candidate_id):
    """후보에 올린 캡처 한 장. 화면은 api/load 대신 이 주소에서 따로 받아 간다."""
    target = clean_text(candidate_id, 40)
    conn = connect()
    try:
        ident = identity(conn)
        ok, refused = guard_read(conn, (conn.execute(
            "SELECT trip_id FROM lodging_candidates WHERE id=?", (target,)
        ).fetchone() or [""])[0], ident)
        if not ok:
            return refused
        row = conn.execute(
            "SELECT image_data, image_name FROM lodging_candidates WHERE id=?", (target,)
        ).fetchone()
        if not row or not row[0]:
            return jsonify(ok=False, message="올린 이미지가 없어요."), 404
        return jsonify(ok=True, id=target, image_name=row[1] or "", data_url=row[0])
    finally:
        conn.close()

@app.post("/api/lodging-candidates/<candidate_id>/confirm")
def api_lodging_confirm(candidate_id):
    """후보를 확정으로 바꾸고, 숙소·비용 정산 줄을 만들거나 같은 줄을 고친다 (중복 없음)."""
    if role_refused():
        return jsonify(ok=False, message="보기 전용이라 저장할 수 없어요."), 403
    target = clean_text(candidate_id, 40)
    conn = connect()
    try:
        ensure_seed(conn)
        ident = identity(conn)
        conn.execute("BEGIN IMMEDIATE")
        try:
            row = candidate_row(conn, target)
            if not row:
                conn.execute("ROLLBACK")
                return jsonify(ok=False, message="숙소 후보를 찾지 못했어요."), 404
            ok, refused = guard_write(conn, row[1], ident)
            if not ok:
                conn.execute("ROLLBACK")
                return refused
            cand = lodging_dict(row)
            if cand["deleted"]:
                conn.execute("ROLLBACK")
                return jsonify(ok=False, message="삭제된 후보예요. 먼저 복구해 주세요."), 404
            doc_row = conn.execute(
                "SELECT doc FROM trips WHERE id=?", (cand["trip_id"],)
            ).fetchone()
            if not doc_row:
                conn.execute("ROLLBACK")
                return jsonify(ok=False, message="여행을 찾지 못했어요."), 404
            doc = json.loads(doc_row[0])
            entries = doc.setdefault("entries", [])

            stay = None
            for entry in entries:
                if entry.get("kind") == "stay" and entry.get("candidate_id") == cand["id"]:
                    stay = entry
                    break
            adopted = False
            if stay is None:
                # 같은 숙소를 손으로 이미 숙소 탭에 넣어 두었다면 그 줄을 그대로 쓴다 (중복 방지)
                for entry in entries:
                    if (entry.get("kind") == "stay" and not entry.get("candidate_id")
                            and (entry.get("hotel") or "").strip() == cand["name"].strip()
                            and (entry.get("check_in") or "") == (cand["checkin"] or "")):
                        stay = entry
                        adopted = True
                        break

            patch = {
                "hotel": cand["name"], "check_in": cand["checkin"],
                "check_out": cand["checkout"], "nights": cand["nights"],
                "amount": cand["price"], "cur": cand["currency"],
                "memo": cand["memo"], "place_id": cand["place_id"],
                "candidate_id": cand["id"],
            }
            created = False
            if stay is None:
                if len(entries) >= MAX_ENTRIES:
                    conn.execute("ROLLBACK")
                    return jsonify(ok=False, message="항목이 너무 많아요."), 413
                clean = clean_entry("stay", patch)
                stay = {
                    "id": "e" + uuid.uuid4().hex[:10], "kind": "stay",
                    "created_at": round(time.time(), 3),
                }
                stay.update(clean)
                entries.append(stay)
                created = True
            else:
                stamp = stay.get("created_at")
                clean = clean_entry("stay", patch, stay)
                clean["id"] = stay.get("id")
                clean["kind"] = "stay"
                clean["created_at"] = stamp
                clean["candidate_id"] = cand["id"]
                stay.clear()
                stay.update(clean)

            reflected = None
            if float(cand["price"] or 0) > 0:
                try:
                    expense, amount, subtotal, cur = reflect_into(doc, stay, "stay")
                    reflected = {
                        "expense_id": expense["id"], "amount": amount,
                        "subtotal": int(round(subtotal)), "cur": cur,
                    }
                except ValueError:
                    reflected = None

            conn.execute(
                "UPDATE lodging_candidates SET status='확정', updated_at=? WHERE id=?",
                (time.time(), cand["id"]),
            )
            doc["updated_at"] = time.time()
            blob = json.dumps(doc, ensure_ascii=False)
            if len(blob.encode("utf-8")) > MAX_TRIP_BYTES:
                conn.execute("ROLLBACK")
                return jsonify(ok=False, message="여행 기록이 너무 커요."), 413
            conn.execute(
                "UPDATE trips SET doc=?, updated_at=? WHERE id=?",
                (blob, doc["updated_at"], cand["trip_id"]),
            )
            bump_rev(conn)
            conn.execute("COMMIT")
        except Exception:
            conn.execute("ROLLBACK")
            raise
        data = payload_dict(conn)
        data["confirmed"] = {
            "candidate_id": cand["id"],
            "stay_entry_id": stay.get("id") if stay else "",
            "created": created,
            "adopted": adopted,
            "expense_id": (stay.get("expense_id") if stay else "") or "",
            "amount": (reflected or {}).get("amount", 0),
            "cur": cand["currency"],
            "status": "확정",
        }
        return jsonify(data)
    finally:
        conn.close()

# --------------------------------------------------------------- 공유 (r10)
# 여행 하나만 골라 나눈다: 🌐 공유를 켜면 6자리 코드가 생기고, 코드로 온 사람은
# 방장 승인(✅) 뒤에 그 여행 하나만 본다. 공유를 끄면 코드도 동행도 바로 무효가 된다.

def share_code_new(conn):
    for _ in range(SHARE_CODE_TRIES):
        code = "%06d" % random.randrange(0, 1000000)
        used = conn.execute(
            "SELECT 1 FROM trips WHERE share_code=? AND visibility='shared'", (code,)
        ).fetchone()
        if not used:
            return code
    return ""

def share_owner_row(conn, ident, trip_id, what="공유"):
    """방장만 할 수 있는 일 — 그 여행의 주인인지 본다. (row, 답할 응답)"""
    row = trip_row(conn, trip_id)
    if not row:
        return None, (jsonify(ok=False, message="여행을 찾지 못했어요."), 404)
    if not ident.get("uid"):
        return None, (jsonify(ok=False, message="보기 전용이라 바꿀 수 없어요."), 403)
    if (row[1] or "") != ident["uid"]:
        return None, (
            jsonify(ok=False, message="‘%s’는 여행을 만든 사람만 할 수 있어요." % what), 403
        )
    return row, None

def share_payload(conn, ident, **extra):
    data = payload_dict(conn, None, ident)
    data.update(extra)
    return jsonify(data)

def do_share_set(conn, ident, trip_id, action):
    row, refused = share_owner_row(conn, ident, trip_id, "공유 바꾸기")
    if refused:
        return refused
    now = time.time()
    code = ""
    if action in ("link_on", "link_off"):
        if (row[2] or "private") != "shared":
            return jsonify(
                ok=False, message="먼저 🌐 동행 공유를 켜 주세요. 동행에게 열린 여행만 보기 전용 링크에도 보여 줄 수 있어요."
            ), 409
        want = 1 if action == "link_on" else 0
        conn.execute("UPDATE trips SET link_public=? WHERE id=?", (want, trip_id))
        bump_rev(conn)
        return share_payload(conn, ident, share={
            "trip_id": trip_id, "visibility": "shared", "share_code": row[3] or "",
            "link_public": bool(want),
            "message": ("🔗 보기 전용 링크에도 보여 줘요." if want
                        else "🔗 링크 공개를 껐어요. 주소를 아는 사람에게도 이 여행이 보이지 않아요."),
        })
    if action == "off":
        conn.execute(
            "UPDATE trips SET visibility='private', share_code='', shared_at=NULL,"
            " link_public=0, updated_at=? WHERE id=?",
            (now, trip_id),
        )
        # 공유를 끄면 코드도 동행 명단도 바로 무효 (남아 있던 승인도 다시 받아야 한다)
        conn.execute("DELETE FROM trip_members WHERE trip_id=?", (trip_id,))
        visibility = "private"
        message = "🔒 나만 보기로 바꿨어요. 공유 코드도 함께 닫혔어요."
    else:
        code = row[3] or ""
        if action == "reissue" or not code:
            code = share_code_new(conn)
            if not code:
                return jsonify(
                    ok=False, message="공유 코드를 만들지 못했어요. 잠시 뒤 다시 시도해 주세요."
                ), 500
        conn.execute(
            "UPDATE trips SET visibility='shared', share_code=?,"
            " shared_at=COALESCE(shared_at, ?), updated_at=? WHERE id=?",
            (code, now, now, trip_id),
        )
        visibility = "shared"
        message = ("🔑 새 공유 코드 %s 를 만들었어요." % code if action == "reissue"
                   else "🌐 공유를 켰어요 · 코드 %s" % code)
    bump_rev(conn)
    return share_payload(
        conn, ident,
        share={"trip_id": trip_id, "visibility": visibility, "share_code": code,
               "message": message},
    )

def do_join(conn, ident, code):
    code = clean_text(code, 6).replace(" ", "")
    if not SHARE_CODE_RE.match(code):
        return jsonify(ok=False, message="공유 코드는 숫자 6자리예요."), 400
    if not ident.get("uid"):
        return jsonify(
            ok=False,
            message="보기 전용에서는 여행 코드를 넣을 수 없어요. 이 앱을 함께 쓰기로 받은 뒤 다시 해 주세요.",
        ), 403
    row = conn.execute(
        "SELECT id, owner_id FROM trips WHERE share_code=? AND visibility='shared'", (code,)
    ).fetchone()
    if not row:
        return jsonify(
            ok=False, message="그 코드로 열 수 있는 공유 여행이 없어요. 코드를 다시 확인해 주세요."
        ), 404
    trip_id, owner_id = row[0], row[1] or ""
    if owner_id == ident["uid"]:
        return share_payload(conn, ident, join={
            "trip_id": trip_id, "status": "owner", "message": "내가 만든 여행이에요."})
    now = time.time()
    current = conn.execute(
        "SELECT id, status FROM trip_members WHERE trip_id=? AND user_id=?",
        (trip_id, ident["uid"]),
    ).fetchone()
    if current and current[1] == "approved":
        return share_payload(conn, ident, join={
            "trip_id": trip_id, "status": "approved", "message": "이미 함께 보고 있어요."})
    if current:
        # 거절당했던 사람이 코드를 다시 넣으면 다시 승인을 기다린다
        conn.execute(
            "UPDATE trip_members SET code=?,"
            " status=CASE WHEN status='rejected' THEN 'pending' ELSE status END,"
            " updated_at=? WHERE id=?",
            (code, now, current[0]),
        )
        member_id = current[0]
    else:
        count = conn.execute(
            "SELECT COUNT(*) FROM trip_members WHERE trip_id=?", (trip_id,)
        ).fetchone()
        if count and count[0] >= MEMBER_MAX:
            return jsonify(ok=False, message="이 여행의 동행이 너무 많아요."), 413
        member_id = "m" + uuid.uuid4().hex[:10]
        conn.execute(
            "INSERT INTO trip_members(id,trip_id,user_id,handle,display_name,status,via,code,"
            " created_at,updated_at) VALUES(?,?,?,?,?,'pending','code',?,?,?)",
            (member_id, trip_id, ident["uid"], ident.get("handle") or "", "", code, now, now),
        )
    bump_rev(conn)
    return share_payload(conn, ident, join={
        "trip_id": trip_id, "member_id": member_id, "status": "pending",
        "message": "⏳ 방장의 승인을 기다리는 중입니다"})

def do_leave(conn, ident, trip_id):
    if not ident.get("uid"):
        return jsonify(ok=False, message="보기 전용이라 바꿀 수 없어요."), 403
    conn.execute(
        "DELETE FROM trip_members WHERE trip_id=? AND user_id=?", (trip_id, ident["uid"])
    )
    bump_rev(conn)
    return share_payload(conn, ident, left={
        "trip_id": trip_id, "message": "이 공유 여행에서 나왔어요."})

def do_member_action(conn, ident, trip_id, action, member_id):
    _, refused = share_owner_row(conn, ident, trip_id, "동행 관리")
    if refused:
        return refused
    if not member_id:
        return jsonify(ok=False, message="어느 동행인지 알려 주세요."), 400
    row = conn.execute(
        "SELECT id, status FROM trip_members WHERE id=? AND trip_id=?", (member_id, trip_id)
    ).fetchone()
    if not row:
        return jsonify(ok=False, message="동행을 찾지 못했어요."), 404
    now = time.time()
    status = "approved"
    if action == "approve":
        conn.execute(
            "UPDATE trip_members SET status='approved', updated_at=? WHERE id=?", (now, member_id)
        )
        message = "✅ 승인했어요. 이제 그 동행자에게 이 여행 하나만 보여요."
    elif action == "reject":
        status = "rejected"
        conn.execute(
            "UPDATE trip_members SET status='rejected', updated_at=? WHERE id=?", (now, member_id)
        )
        message = "❌ 거절했어요. 그 사람에게는 여행 내용이 보이지 않아요."
    else:
        status = "removed"
        conn.execute("DELETE FROM trip_members WHERE id=?", (member_id,))
        message = "🚫 공유를 해제했어요. 그 동행자는 이 여행을 더 볼 수 없어요."
    bump_rev(conn)
    return share_payload(conn, ident, member={
        "trip_id": trip_id, "member_id": member_id, "status": status, "message": message})

def do_invite(conn, ident, trip_id, handle, name, user_id):
    """방장이 고른 피클 연락처를 승인된 동행으로 바로 넣는다 (코드 없이 열리게)."""
    row, refused = share_owner_row(conn, ident, trip_id, "연락처 초대")
    if refused:
        return refused
    if (row[2] or "private") != "shared":
        return jsonify(
            ok=False, message="먼저 🌐 공유를 켜 주세요. 공유 중인 여행에만 연락처를 초대할 수 있어요."
        ), 409
    handle = clean_text(handle, 60)
    name = clean_text(name, 60)
    user_id = clean_text(user_id, 80)
    if not (handle or name or user_id):
        return jsonify(ok=False, message="초대할 사람의 핸들·이름·아이디 중 하나는 있어야 해요."), 400
    now = time.time()
    found = None
    if user_id:
        found = conn.execute(
            "SELECT id FROM trip_members WHERE trip_id=? AND user_id=?", (trip_id, user_id)
        ).fetchone()
    if not found:
        for mid, mhand, mname in conn.execute(
            "SELECT id, handle, display_name FROM trip_members WHERE trip_id=?"
            " AND (user_id IS NULL OR user_id='')",
            (trip_id,),
        ).fetchall():
            if (handle and handle_key(mhand) == handle_key(handle)) or (
                name and handle_key(mname) == handle_key(name)
            ):
                found = (mid,)
                break
    if found:
        member_id = found[0]
        conn.execute(
            "UPDATE trip_members SET user_id=?, handle=?, display_name=?, status='approved',"
            " via='invite', updated_at=? WHERE id=?",
            (user_id, handle, name, now, member_id),
        )
    else:
        count = conn.execute(
            "SELECT COUNT(*) FROM trip_members WHERE trip_id=?", (trip_id,)
        ).fetchone()
        if count and count[0] >= MEMBER_MAX:
            return jsonify(ok=False, message="이 여행의 동행이 너무 많아요."), 413
        member_id = "m" + uuid.uuid4().hex[:10]
        conn.execute(
            "INSERT INTO trip_members(id,trip_id,user_id,handle,display_name,status,via,code,"
            " created_at,updated_at) VALUES(?,?,?,?,?,'approved','invite','',?,?)",
            (member_id, trip_id, user_id, handle, name or handle, now, now),
        )
    bump_rev(conn)
    return share_payload(conn, ident, invite={
        "trip_id": trip_id, "member_id": member_id, "user_id": user_id,
        "handle": handle, "display_name": name or handle, "status": "approved",
        "message": "📨 %s 님을 이 여행의 동행으로 넣었어요." % (name or handle or user_id),
    })

@app.post("/api/share")
def api_share():
    """공유 켜기·끄기·코드 재발급·링크 공개·코드로 참여·나가기·동행 승인/거절/해제·연락처 초대.

    action: on | off | reissue | link_on | link_off | join | leave | approve | reject
            | remove | invite
    """
    if role_refused():
        return jsonify(ok=False, message="보기 전용이라 바꿀 수 없어요."), 403
    body = request.get_json(silent=True)
    if not isinstance(body, dict):
        return jsonify(ok=False, message="요청을 이해하지 못했어요."), 400
    action = clean_text(body.get("action"), 12) or "on"
    trip_id = clean_text(body.get("trip_id"), 40)
    conn = connect()
    try:
        ensure_seed(conn)
        ident = identity(conn)
        if action in ("on", "off", "reissue", "link_on", "link_off"):
            return do_share_set(conn, ident, trip_id, action)
        if action == "join":
            return do_join(conn, ident, body.get("code"))
        if action == "leave":
            return do_leave(conn, ident, trip_id)
        if action in ("approve", "reject", "remove"):
            return do_member_action(
                conn, ident, trip_id, action,
                clean_text(body.get("member_id") or body.get("user_id"), 80),
            )
        if action == "invite":
            return do_invite(
                conn, ident, trip_id, body.get("handle"), body.get("name"), body.get("user_id")
            )
        return jsonify(ok=False, message="알 수 없는 요청이에요."), 400
    finally:
        conn.close()

@app.post("/api/trips/join")
def api_trips_join():
    """6자리 공유 코드로 참여 신청 — 방장 승인 전에는 여행 본문이 내려가지 않는다."""
    if role_refused():
        return jsonify(ok=False, message="보기 전용이라 바꿀 수 없어요."), 403
    body = request.get_json(silent=True)
    body = body if isinstance(body, dict) else {}
    conn = connect()
    try:
        ensure_seed(conn)
        return do_join(conn, identity(conn), body.get("code"))
    finally:
        conn.close()

def _member_route(trip_id, action):
    body = request.get_json(silent=True)
    body = body if isinstance(body, dict) else {}
    if role_refused():
        return jsonify(ok=False, message="보기 전용이라 바꿀 수 없어요."), 403
    conn = connect()
    try:
        ensure_seed(conn)
        return do_member_action(
            conn, identity(conn), clean_text(trip_id, 40), action,
            clean_text(body.get("member_id") or body.get("user_id"), 80),
        )
    finally:
        conn.close()

@app.post("/api/trips/<trip_id>/members/approve")
def api_members_approve(trip_id):
    return _member_route(trip_id, "approve")

@app.post("/api/trips/<trip_id>/members/reject")
def api_members_reject(trip_id):
    return _member_route(trip_id, "reject")

@app.post("/api/trips/<trip_id>/members/remove")
def api_members_remove(trip_id):
    return _member_route(trip_id, "remove")

@app.post("/api/trips/<trip_id>/invite-contact")
def api_invite_contact(trip_id):
    body = request.get_json(silent=True)
    body = body if isinstance(body, dict) else {}
    if role_refused():
        return jsonify(ok=False, message="보기 전용이라 바꿀 수 없어요."), 403
    conn = connect()
    try:
        ensure_seed(conn)
        return do_invite(
            conn, identity(conn), clean_text(trip_id, 40), body.get("handle"),
            body.get("name"), body.get("user_id"),
        )
    finally:
        conn.close()

@app.get("/api/whoami")
def api_whoami():
    """지금 요청에 실려 온 신원을 그대로 보여 준다 (사람을 잇는 값이 오는지 확인용)."""
    conn = connect()
    try:
        ident = identity(conn)
        return jsonify(
            ok=True, version=VERSION, user_id=ident["uid"], role=ident["role"],
            handle=ident["handle"], is_owner=ident["owner"],
            headers=[k for k in request.headers.keys() if k.lower().startswith("x-")],
        )
    finally:
        conn.close()

# ---------------------------------------------------- 하단 개발자 앱 목록

@app.post("/api/footer-links")
def api_footer_links():
    """하단 개발자 앱 목록을 바꾼다. 만든 사람(owner)만 저장할 수 있다."""
    if caller_role() != "owner":
        return jsonify(ok=False, message="하단 목록은 만든 사람만 바꿀 수 있어요."), 403
    body = request.get_json(silent=True)
    if not isinstance(body, dict):
        return jsonify(ok=False, message="요청을 이해하지 못했어요."), 400
    conn = connect()
    try:
        ensure_seed(conn)
        conn.execute("BEGIN IMMEDIATE")
        try:
            if body.get("reset"):
                conn.execute("DELETE FROM kv WHERE k=?", (DEV_APPS_KEY,))
            else:
                apps = clean_dev_apps(body.get("links"))
                conn.execute(
                    "INSERT OR REPLACE INTO kv(k,v) VALUES(?,?)",
                    (DEV_APPS_KEY, json.dumps(apps, ensure_ascii=False)),
                )
            bump_rev(conn)
            conn.execute("COMMIT")
        except ValueError as err:
            conn.execute("ROLLBACK")
            return jsonify(ok=False, message=str(err)), 400
        except Exception:
            conn.execute("ROLLBACK")
            raise
        data = payload_dict(conn)
        data["dev_apps"] = dev_apps_from_meta(conn)
        return jsonify(data)
    finally:
        conn.close()

# ------------------------------------------------------------- 자체 빌드(.zip)
# 이 미니앱의 페이지·서버 코드를 zip 한 개로 담아 준다. 받은 사람이 자기 피클 채팅에
# 올리면 같은 여행 앱을 자기 계정에 다시 만든다.
#
# 이 플랫폼은 백엔드 실행 폴더에 .py 만 넣고 페이지(index.html)는 넣지 않는다. 그래서
#   ① 실행 폴더에 원본이 있으면 그것을 담고(내 컴퓨터·시험 환경),
#   ② 없으면 bundle_source.py 에 담아 둔 사본(base64(zlib))으로 담는다.
# 사본은 tools/build_tp_bundle_source.py 가 만든다. 페이지를 고치면 다시 돌린다.
BUNDLE_NAME = "travel-planner.zip"
BUNDLE_PAGE = "index.html"
# bundle_source.py 도 상자에 넣는다. 그래야 이 .zip 으로 새로 만든 사본도 자기 설치 파일을
# 다시 만들어 다른 사람에게 내려 줄 수 있다(사본의 실행 폴더에는 페이지가 없다).
BUNDLE_FILES = (BUNDLE_PAGE, "app.py", "dev_app_list.py", "bundle_source.py")
BUNDLE_DIRS = ()
BUNDLE_SKIP_DIRS = ("__pycache__", "tests", "test", "_data")
BUNDLE_SKIP_EXT = (
    ".db", ".db-wal", ".db-shm", ".sqlite", ".sqlite3", ".pyc", ".pyo", ".zip",
)

try:  # 배포본에 담아 둔 페이지 사본 (없으면 실행 폴더의 원본만 쓴다)
    import bundle_source
except Exception:  # noqa: BLE001
    bundle_source = None

def bundle_allowed(rel_path):
    """상자에 넣어도 되는 파일인가 (숨김·DB·캐시·시험 폴더 제외)."""
    for part in rel_path.replace("\\", "/").split("/"):
        if not part or part.startswith("."):
            return False
        if part in BUNDLE_SKIP_DIRS:
            return False
    return not rel_path.lower().endswith(BUNDLE_SKIP_EXT)

def bundle_files_from_disk(root):
    out = []
    for name in BUNDLE_FILES:
        path = Path(root) / name
        if path.is_file() and bundle_allowed(name):
            out.append((name, str(path)))
    for folder in BUNDLE_DIRS:
        base = Path(root) / folder
        if not base.is_dir():
            continue
        for path in sorted(base.rglob("*")):
            if not path.is_file():
                continue
            rel = path.relative_to(root).as_posix()
            if bundle_allowed(rel):
                out.append((rel, str(path)))
    return out

def bundle_bytes_from_source():
    out = {}
    if bundle_source is None:
        return out
    for name, entry in getattr(bundle_source, "FILES", {}).items():
        if not bundle_allowed(name):
            continue
        try:
            out[name] = zlib.decompress(base64.b64decode(entry["z"]))
        except Exception:  # noqa: BLE001
            continue
    return out

# 상자 안 페이지·서버 코드의 기본값을 지금 설정값으로 바꾼다. 그 .zip 으로 새로 만든
# 사본도 첫 화면부터 같은 하단 목록을 보여 준다 (사본의 주인이 나중에 또 바꿀 수 있다).
# 바꿀 자리는 두 곳뿐이며, 각 줄 끝의 표식으로 찾는다.
#   app.py    : DEFAULT_DEV_APPS = [...]  # @dev-apps
#   index.html: var DEV_APPS_DEFAULT = [...];  // @dev-apps
APP_DEV_APPS_MARK = "# @dev-apps"
PAGE_DEV_APPS_MARK = "// @dev-apps"

def bake_dev_apps_file(name, data, apps):
    if name == BUNDLE_PAGE:
        line = ("  var DEV_APPS_DEFAULT = %s;  %s"
                % (json.dumps(apps, ensure_ascii=False), PAGE_DEV_APPS_MARK)).encode("utf-8")
        out, hits = re.subn(
            rb"(?m)^[ \t]*var DEV_APPS_DEFAULT = .*?;  // @dev-apps\s*$", lambda m: line, data
        )
        return out if hits else data
    if name == "app.py":
        line = ("DEFAULT_DEV_APPS = %s  %s"
                % (json.dumps(apps, ensure_ascii=False), APP_DEV_APPS_MARK)).encode("utf-8")
        out, hits = re.subn(
            rb"(?m)^DEFAULT_DEV_APPS = .*?  # @dev-apps\s*$", lambda m: line, data
        )
        return out if hits else data
    return data

def bundle_zip_info(name):
    """같은 원본이면 같은 바이트가 나오도록 시각을 고정한다."""
    info = zipfile.ZipInfo(name, date_time=(1980, 1, 1, 0, 0, 0))
    info.compress_type = zipfile.ZIP_DEFLATED
    return info

@app.get("/api/bundle")
def api_bundle():
    """설치 파일(.zip) — 페이지·서버 코드·공용 목록 모듈을 그대로 담는다."""
    root = Path(__file__).resolve().parent
    conn = connect()
    try:
        apps = dev_apps_from_meta(conn)
    finally:
        conn.close()
    buf = io.BytesIO()
    written = []
    with zipfile.ZipFile(buf, "w", zipfile.ZIP_DEFLATED, compresslevel=9) as zf:
        for name, path in bundle_files_from_disk(root):
            with open(path, "rb") as fh:
                data = fh.read()
            zf.writestr(bundle_zip_info(name), bake_dev_apps_file(name, data, apps),
                        compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
            written.append(name)
        for name, data in sorted(bundle_bytes_from_source().items()):
            if name in written:
                continue
            zf.writestr(bundle_zip_info(name), bake_dev_apps_file(name, data, apps),
                        compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
            written.append(name)
    if BUNDLE_PAGE not in written or "app.py" not in written:
        return jsonify(ok=False, message="설치 파일로 담을 원본을 찾지 못했어요."), 500
    return Response(
        buf.getvalue(),
        mimetype="application/zip",
        headers={
            "Content-Disposition": "attachment; filename=%s" % BUNDLE_NAME,
            "Cache-Control": "no-store",
        },
    )
