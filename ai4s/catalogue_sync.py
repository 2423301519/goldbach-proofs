"""Refresh AI4S catalogue metadata from the Goldbach research API."""

import argparse
import hashlib
import json
import os
import re
import time
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from urllib.parse import urlsplit

import httpx
from psycopg.types.json import Jsonb

from integrations import MODULE
from collaboration import connection

def research_origin(value):
    target = urlsplit(value)
    if (target.scheme != "https" or not target.hostname or target.username is not None
            or target.query or target.fragment
            or not re.fullmatch(r"(?:/[A-Za-z0-9_-]+)*/?", target.path)):
        raise ValueError("GOLDBACH_RESEARCH_ORIGIN must be an HTTPS URL with an optional path prefix")
    return target.geturl().rstrip("/")


ORIGIN = research_origin(os.getenv("GOLDBACH_RESEARCH_ORIGIN") or "https://www.goldbach.tech")
DESK_SLUG = re.compile(r"[a-z0-9]+(?:-[a-z0-9]+)*")
TASK_ID = re.compile(r"L-[A-Za-z0-9_.-]{1,160}")
SHA256 = re.compile(r"[a-f0-9]{64}")


def desk_path(desk, endpoint):
    if not DESK_SLUG.fullmatch(desk) or len(desk) > 80:
        raise ValueError("invalid_goldbach_desk")
    return ("" if desk == "goldbach" else "/problems/" + desk) + "/api/" + endpoint


def check_task_admission(desk, task_id, statement_sha256, *, for_submission=False):
    """Read the active CI ledger before admitting work against a cached task."""
    try:
        with httpx.Client(base_url=ORIGIN, timeout=5, follow_redirects=False, trust_env=False) as client:
            response = client.get(desk_path(desk, "task-admission"), params={"lemma": task_id})
            response.raise_for_status()
            admission = response.json()
    except (httpx.HTTPError, ValueError) as error:
        raise ValueError("goldbach_task_admission_unavailable") from error
    if not isinstance(admission, dict) or admission.get("id") != task_id:
        raise ValueError("goldbach_task_admission_unavailable")
    if statement_sha256 and admission.get("statement_sha256") != statement_sha256:
        raise ValueError("goldbach_task_statement_changed")
    state = admission.get("state")
    if state == "open":
        return None
    if state == "resolved":
        raise ValueError("goldbach_task_already_resolved")
    if state == "closed":
        raise ValueError("goldbach_task_not_open_on_record")
    if state in {"grace_period", "grace_closed"}:
        if not for_submission:
            raise ValueError("grace_period_no_new_work")
        cutoff = admission.get("closes_at")
        if type(cutoff) is not int or cutoff <= 0:
            raise ValueError("goldbach_task_admission_unavailable")
        if state == "grace_closed" or time.time() >= cutoff:
            raise ValueError("grace_submission_closed")
        return cutoff
    raise ValueError("goldbach_task_admission_unavailable")


def verified_manifest(data, previous=None):
    if not isinstance(data, dict):
        raise ValueError("invalid_goldbach_manifest")
    token = data.get("manifest_sha256")
    if not isinstance(token, str) or not SHA256.fullmatch(token):
        raise ValueError("invalid_goldbach_manifest_sha256")
    manifest = data.get("manifest")
    if manifest is None and previous and token == previous[0]:
        manifest = previous[1]
    if not isinstance(manifest, list) or not 1 <= len(manifest) <= 50_000:
        raise ValueError("invalid_goldbach_manifest")
    task_ids = set()
    for entry in manifest:
        if not isinstance(entry, list) or len(entry) != 3:
            raise ValueError("invalid_goldbach_manifest_entry")
        task_id, generated, digest = entry
        if (not isinstance(task_id, str) or not TASK_ID.fullmatch(task_id) or task_id in task_ids
                or type(generated) is not bool or not isinstance(digest, str) or not SHA256.fullmatch(digest)):
            raise ValueError("invalid_goldbach_manifest_entry")
        task_ids.add(task_id)
    encoded = json.dumps(manifest, separators=(",", ":")).encode()
    if hashlib.sha256(encoded).hexdigest() != token:
        raise ValueError("goldbach_manifest_sha256_mismatch")
    proved = data.get("proved")
    if not isinstance(proved, list) or any(type(i) is not int or not 0 <= i < len(manifest) for i in proved):
        raise ValueError("invalid_goldbach_proved")
    return token, manifest, set(proved)


def fetch_manifest(client, desk, previous):
    params = {"view": "compact"}
    if previous:
        params["known_manifest"] = previous[0]
    response = client.get(desk_path(desk, "catalogue-status"), params=params)
    response.raise_for_status()
    data = response.json()
    token, manifest, proved = verified_manifest(data, previous)
    grace = data.get("grace", {})
    ids = {item[0] for item in manifest}
    if not isinstance(grace, dict) or not grace.keys() <= ids:
        raise ValueError("invalid_goldbach_grace")
    for window in grace.values():
        if (not isinstance(window, dict) or window.keys() != {"state","opened_at","closes_at","pending_points"}
                or window["state"] not in {"grace_period","awaiting_settlement"}
                or any(type(window[k]) is not int or window[k] <= 0 for k in ("opened_at","closes_at","pending_points"))
                or window["opened_at"] >= window["closes_at"]):
            raise ValueError("invalid_goldbach_grace")
    return desk, token, manifest, proved, datetime.now(timezone.utc), grace


def apply_manifest(db, desk, token, manifest, proved, checked_at, grace=None):
    db.execute("SELECT pg_advisory_xact_lock(112349865)")
    latest = db.execute("SELECT checked_at FROM catalogue_live_manifests WHERE desk=%s", (desk,)).fetchone()
    if latest and latest[0] > checked_at:
        return 0, 0
    current = {row[0]: row[1:] for row in db.execute(
        "SELECT task_id,statement_hash,upstream_verified FROM catalogue_tasks WHERE desk=%s", (desk,))}
    incoming = {
        task_id: (digest, index in proved)
        for index, (task_id, _, digest) in enumerate(manifest)
    }
    changed = [(desk, task_id, *state) for task_id, state in incoming.items() if current.get(task_id) != state]
    removed = list(current.keys() - incoming.keys())
    if changed:
        with db.cursor() as cursor:
            cursor.executemany("""INSERT INTO catalogue_tasks AS old
                (desk,task_id,statement_hash,upstream_verified) VALUES (%s,%s,%s,%s)
                ON CONFLICT(desk,task_id) DO UPDATE SET
                    statement=CASE WHEN old.statement_hash=excluded.statement_hash THEN old.statement END,
                    title=CASE WHEN old.statement_hash=excluded.statement_hash THEN old.title END,
                    target_descriptor=NULL, target_observed_at=NULL, target_refresh_at=NULL,
                    statement_hash=excluded.statement_hash, upstream_verified=excluded.upstream_verified""", changed)
    if removed:
        db.execute("DELETE FROM catalogue_tasks WHERE desk=%s AND task_id=ANY(%s)", (desk, removed))
    if grace is not None:
        db.execute("UPDATE catalogue_tasks SET grace=NULL WHERE desk=%s AND grace IS NOT NULL AND NOT(task_id=ANY(%s))",
                   (desk,list(grace)))
        for task_id, window in grace.items():
            db.execute("UPDATE catalogue_tasks SET grace=%s WHERE desk=%s AND task_id=%s AND grace IS DISTINCT FROM %s",
                       (Jsonb(window),desk,task_id,Jsonb(window)))
    db.execute("""INSERT INTO catalogue_live_manifests(desk,manifest_sha256,manifest,checked_at)
        VALUES (%s,%s,%s,%s)
        ON CONFLICT (desk) DO UPDATE SET manifest_sha256=excluded.manifest_sha256,
            manifest=excluded.manifest, checked_at=excluded.checked_at""",
        (desk, token, Jsonb(manifest), checked_at))
    return len(changed), len(removed)


GENERATED_CUT = re.compile(r"-cut-[a-f0-9]{24}$")
RESEARCH_TERMS = re.compile(
    r"goldbach[- ](?:equiv|main[- ]conjecture)|equivalent to.{0,35}goldbach|strong goldbach|"
    r"bombieri[ -]vinogradov|deep[ -]minor|deeper minor arcs|"
    r"\bconjecture\s*:|猜想\s*[：:]|"
    r"哥德巴赫.{0,12}等价|等价.{0,12}哥德巴赫|强哥德巴赫|深次弧",
    re.IGNORECASE,
)


def task_selection(row):
    task_id = row["id"]
    role = row.get("role")
    if row.get("challenge_only") is True:
        return "challenge", "upstream_challenge_only"
    if GENERATED_CUT.search(task_id) or isinstance(row.get("cut_origin"), dict):
        return "research", "generated_cut_premise"
    labels = row.get("plain_statement")
    text = " ".join(str(value)[:2000] for value in labels.values()) if isinstance(labels, dict) else ""
    if (role in ("target", "conditional")
            or str(row.get("track") or "").startswith(("frontier", "linnik"))
            or RESEARCH_TERMS.search(f"{task_id} {text}")):
        return "research", "open_research_target"
    if role == "lemma":
        return "candidate", "upstream_lemma"
    return "unassessed", "difficulty_not_established"


def store_task_details(db, desk, task_id, digest, item, title, observed_at):
    statement, file = item.get("statement"), item.get("file")
    if (item.get("id") != task_id or not isinstance(statement,str)
            or hashlib.sha256(statement.encode()).hexdigest() != digest):
        return 0
    module = file[5:-5].replace("/",".") if isinstance(file,str) else ""
    imports = item.get("imports",[])
    descriptor = None
    if (MODULE.fullmatch(module) and file == "lean/" + module.replace(".","/") + ".lean"
            and item.get("module",module) == module and isinstance(imports,list)
            and all(isinstance(i,str) and MODULE.fullmatch(i) for i in imports)):
        refuted = item.get("refutation")
        open_task = (item.get("resolved") is False and item.get("proved") is not True
                     and (item.get("claims_closed") is not True or isinstance(item.get("grace"), dict))
                     and item.get("cut_reason") != "settled"
                     and not (isinstance(refuted,dict) and refuted.get("status")=="verified"))
        category, reason = task_selection(item)
        fields = ("plain_statement","track","role","challenge_only","proved","resolved","cut_reason","refutation",
                  "latest","cut_origin","active_claims","pending_verifications","points")
        info = {k:item[k] for k in fields if k in item}
        for key in ("active_claims","pending_verifications","points"):
            if type(info.get(key)) is not int or info[key]<0:
                info.pop(key,None)
        descriptor = Jsonb({"file":file,"module":module,"imports":imports,"open":open_task,"category":category,
                            "reason":reason,"info":info})
    return db.execute("""UPDATE catalogue_tasks SET statement=%s,title=coalesce(%s,title),
        target_descriptor=%s,target_observed_at=%s WHERE desk=%s AND task_id=%s AND statement_hash=%s
        AND (target_observed_at IS NULL OR target_observed_at<=%s)""",
        (statement,title,descriptor,observed_at,desk,task_id,digest,observed_at)).rowcount


def local_task_package(db, desk, task_id, digest, *, for_submission=False):
    row = db.execute("""SELECT statement_hash,statement,target_descriptor,target_observed_at,upstream_verified,grace
        FROM catalogue_tasks WHERE desk=%s AND task_id=%s FOR SHARE""",(desk,task_id)).fetchone()
    if not row or not row[2]:
        raise ValueError("goldbach_task_descriptor_not_synced")
    current, statement, target, observed, proved, grace = row
    if digest and current != digest:
        raise ValueError("goldbach_task_statement_changed")
    within_grace = (for_submission and isinstance(grace, dict)
                    and grace.get("state") == "grace_period" and type(grace.get("closes_at")) is int
                    and time.time() < grace["closes_at"])
    if proved or ((grace is not None or not target["open"]) and not within_grace):
        if isinstance(grace, dict):
            raise ValueError("grace_submission_closed" if for_submission else "grace_period_no_new_work")
        raise ValueError("goldbach_task_not_open_on_record")
    return {"task_id":task_id,"statement":statement,"statement_sha256":current,
            "file":target["file"],"module":target["module"],"imports":target["imports"],
            **({"grace":grace} if within_grace else {}),
            "target_observed_at":observed.isoformat()}


def fetch_and_store_statement(client, desk, task_id, digest):
    observed_at = datetime.now(timezone.utc)
    response = client.get(desk_path(desk, "task"), params={"lemma": task_id})
    response.raise_for_status()
    item = response.json()
    labels = item.get("plain_statement") or {}
    title = labels.get("zh") or labels.get("en")
    with connection() as db:
        return store_task_details(db,desk,task_id,digest,item,title,observed_at)


def refresh_task_details(client):
    with connection() as db:
        missing = db.execute("""WITH due AS (
            SELECT desk,task_id FROM catalogue_tasks ORDER BY target_refresh_at NULLS FIRST,desk,task_id
            LIMIT 12 FOR UPDATE SKIP LOCKED)
            UPDATE catalogue_tasks t SET target_refresh_at=now() FROM due
            WHERE t.desk=due.desk AND t.task_id=due.task_id RETURNING t.desk,t.task_id,t.statement_hash""").fetchall()
    filled = 0
    for row in missing:
        try:
            filled += fetch_and_store_statement(client,*row)
        except (ValueError, httpx.HTTPError):
            continue
    return filled


def backfill_statements():
    with connection() as db:
        missing = db.execute("""SELECT desk,task_id,statement_hash FROM catalogue_tasks
            WHERE statement IS NULL OR target_observed_at IS NULL ORDER BY desk,task_id""").fetchall()
    filled = consecutive_errors = 0
    print(f"Missing statements at start: {len(missing)}",flush=True)
    with httpx.Client(base_url=ORIGIN,timeout=8,follow_redirects=False,trust_env=False) as client:
        for attempted,row in enumerate(missing,1):
            started=time.monotonic()
            try:
                filled += fetch_and_store_statement(client,*row)
                consecutive_errors=0
            except (ValueError,httpx.HTTPError) as error:
                consecutive_errors += 1
                if consecutive_errors>=3:
                    print(f"Backfill paused after repeated upstream errors. Filled {filled}. {error}",flush=True)
                    return False
            if attempted % 100 == 0:
                print(f"Checked {attempted}/{len(missing)}. Filled {filled}.",flush=True)
            time.sleep(max(0,1-(time.monotonic()-started)))
    print(f"Backfill sweep complete. Filled {filled}/{len(missing)}.",flush=True)
    return True


def sync_catalogue():
    with connection() as db:
        desks = [row[0] for row in db.execute("SELECT DISTINCT desk FROM catalogue_tasks ORDER BY desk")]
        previous = {row[0]: row[1:] for row in db.execute(
            "SELECT desk,manifest_sha256,manifest FROM catalogue_live_manifests")}
    results = {}
    with httpx.Client(base_url=ORIGIN, timeout=8, follow_redirects=False, trust_env=False) as client:
        with ThreadPoolExecutor(max_workers=2) as pool:
            requests = [(desk, pool.submit(fetch_manifest, client, desk, previous.get(desk))) for desk in desks]
            for desk, request in requests:
                try:
                    manifest = request.result()
                    with connection() as db:
                        changed, removed = apply_manifest(db, *manifest)
                    results[desk] = {"checked_at": manifest[4].isoformat(), "changed": changed, "removed": removed}
                except (ValueError, httpx.HTTPError) as error:
                    results[desk] = {"error": str(error)}
        print(json.dumps({"desks": results, "filled": refresh_task_details(client)}, ensure_ascii=False))
    return bool(desks) and all("error" not in result for result in results.values())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backfill", action="store_true", help="Cache missing public statements at a bounded rate.")
    args = parser.parse_args()
    raise SystemExit(0 if (backfill_statements() if args.backfill else sync_catalogue()) else 1)
