"""Store minimum-field, read-only Goldbach snapshots in the AI4S database."""

import argparse
import json
import re
import resource
import sys
import time
from datetime import datetime, timezone

import httpx
from psycopg.types.json import Jsonb

from catalogue_sync import DESK_SLUG, ORIGIN, TASK_ID, desk_path, verified_manifest
from collaboration import connection

PUBLIC = {"scores", "public_tasks"}
RESTRICTED = {"github_users", "active_assignments", "site_logins"}
STATES = {"working", "submitted", "checking"}
HANDLE = re.compile(r"[A-Za-z0-9_.-]{1,80}")
RANK_PAGE_SIZE = 50
MAX_DOCUMENT_BYTES = 8 * 1024 * 1024


def read_json(client, path, params):
    for attempt in range(2):
        try:
            with client.stream("GET", path, params=params) as response:
                response.raise_for_status()
                content = bytearray()
                for chunk in response.iter_bytes():
                    content.extend(chunk)
                    if len(content) > MAX_DOCUMENT_BYTES:
                        raise ValueError("goldbach_import_response_too_large")
            return json.loads(content), len(content)
        except (httpx.TransportError, httpx.HTTPStatusError) as exc:
            if attempt or isinstance(exc, httpx.HTTPStatusError) and exc.response.status_code < 500:
                raise
            time.sleep(1)


def valid_desk(desk):
    if len(desk) > 80 or not DESK_SLUG.fullmatch(desk):
        raise ValueError("invalid_goldbach_desk")


def write_snapshots(snapshots):
    with connection() as db:
        with db.cursor() as cursor:
            cursor.executemany("""INSERT INTO goldbach_import_snapshots(desk,dataset,captured_at,source,records)
                VALUES (%s,%s,%s,%s,%s) ON CONFLICT(desk,dataset) DO UPDATE SET
                    captured_at=excluded.captured_at,source=excluded.source,records=excluded.records
                WHERE goldbach_import_snapshots.captured_at<=excluded.captured_at""",
                [(desk,dataset,captured_at,source,Jsonb(records))
                 for desk,dataset,captured_at,source,records in snapshots])


def rank_rows(client, path):
    downloaded = 0

    def page(offset):
        nonlocal downloaded
        data, size = read_json(client, path, {"mode":"all_time","offset":offset,"limit":RANK_PAGE_SIZE})
        downloaded += size
        return data

    for _ in range(3):
        first = page(0)
        total = first.get("total")
        if type(total) is not int or not 0 <= total <= 50_000:
            raise ValueError("goldbach_import_invalid_ranking_total")
        rows = []
        for offset in range(0, max(1,total), RANK_PAGE_SIZE):
            data = first if offset == 0 else page(offset)
            items = data.get("items")
            if (data.get("total") != total or data.get("offset") != offset
                    or not isinstance(items,list) or len(items) != min(RANK_PAGE_SIZE,total-offset)):
                break
            rows.extend(items)
        else:
            if total > RANK_PAGE_SIZE and page(0) != first:
                continue
            clean = []
            seen = set()
            for rank, row in enumerate(rows, 1):
                handle = row.get("handle")
                points, accepted, cuts = row.get("points"), row.get("accepted"), row.get("cuts",0)
                if (not isinstance(handle,str) or not HANDLE.fullmatch(handle)
                        or any(type(v) is not int or v < 0 for v in (points,accepted,cuts))):
                    raise ValueError("goldbach_import_invalid_ranking_row")
                if handle.casefold() in seen:
                    break
                seen.add(handle.casefold())
                item = {"rank":rank,"handle":handle,"points":points,"accepted":accepted,"cuts":cuts}
                if type(row.get("latest_accepted_at")) is int:
                    item["latest_accepted_at"] = row["latest_accepted_at"]
                clean.append(item)
            else:
                return clean, downloaded
    raise ValueError("goldbach_import_rankings_changed")


def public_import():
    with connection() as db:
        desks = [row[0] for row in db.execute("SELECT DISTINCT desk FROM catalogue_tasks ORDER BY desk")]
        previous = {row[0]:row[1:] for row in db.execute(
            "SELECT desk,manifest_sha256,manifest FROM catalogue_live_manifests")}
    outcome = {}
    with httpx.Client(base_url=ORIGIN, timeout=15, follow_redirects=False, trust_env=False) as client:
        for desk in desks:
            result = {}
            now = datetime.now(timezone.utc)
            ranks = desk_path(desk,"rankings")
            try:
                scores, size = rank_rows(client,ranks)
                write_snapshots([(desk,"scores",now,f"{ORIGIN}{ranks}?mode=all_time",scores)])
                result.update(scores=len(scores), scores_response_bytes=size)
            except (ValueError,httpx.HTTPError) as exc:
                result["scores_error"] = str(exc)
            progress = desk_path(desk,"catalogue-status")
            try:
                params = {"view":"compact"}
                if desk in previous:
                    params["known_manifest"] = previous[desk][0]
                data, size = read_json(client,progress,params)
                _, manifest, _ = verified_manifest(data,previous.get(desk))
                ids = {row[0] for row in manifest}
                assignment = data["desk"]["assignments"]
                if not isinstance(assignment,dict):
                    raise ValueError("goldbach_import_invalid_public_activity")
                tasks = [{"task_id":task,"state":state} for task,state in sorted(assignment.items())
                         if task in ids and isinstance(state,str) and state in STATES]
                write_snapshots([(desk,"public_tasks",datetime.now(timezone.utc),
                                  f"{ORIGIN}{progress}?view=compact",tasks)])
                result.update(public_tasks=len(tasks), public_task_response_bytes=size)
            except (KeyError,ValueError,httpx.HTTPError) as exc:
                result["public_tasks_error"] = str(exc)
            outcome[desk] = result
    return outcome


def private_record(dataset, row):
    if dataset == "github_users":
        if type(row["github_uid"]) is not int or not 0 < row["github_uid"] < 2**63:
            raise ValueError("invalid_imported_github_uid")
        return {k:row[k] for k in ("github_uid","handle","identity_updated_at")}
    if dataset == "active_assignments":
        if not isinstance(row["task_id"],str) or not TASK_ID.fullmatch(row["task_id"]) or row["state"] not in STATES:
            raise ValueError("invalid_imported_active_assignment")
        return {k:row[k] for k in ("task_id","github_uid","handle","state","kind","claimed_at")}
    return {k:row[k] for k in ("user_id","display_name","github_handle","last_login_at","active_session")}


def private_import(text):
    document = json.loads(text)
    stamp = datetime.fromisoformat(document["captured_at"])
    if stamp.tzinfo is None:
        raise ValueError("goldbach_import_missing_timezone")
    snapshots = []
    for entry in document["snapshots"]:
        desk, dataset = entry["desk"], entry["dataset"]
        valid_desk(desk)
        if dataset not in RESTRICTED:
            raise ValueError("invalid_goldbach_import_dataset")
        records = [private_record(dataset,row) for row in entry["records"]]
        snapshots.append((desk,dataset,stamp,"goldbach_authorized_readonly_export",records))
    write_snapshots(snapshots)
    return {f"{desk}:{dataset}":len(records) for desk,dataset,_,_,records in snapshots}


def summary(include_restricted=False):
    allowed = sorted(PUBLIC|RESTRICTED if include_restricted else PUBLIC)
    with connection() as db:
        rows = db.execute("""SELECT desk,dataset,captured_at,source,jsonb_array_length(records),pg_column_size(records)
            FROM goldbach_import_snapshots WHERE dataset=ANY(%s) ORDER BY desk,dataset""",(allowed,)).fetchall()
        relation_bytes = db.execute("SELECT pg_total_relation_size('goldbach_import_snapshots')").fetchone()[0]
        unique_handles = db.execute("""SELECT count(DISTINCT lower(item->>'handle'))
            FROM goldbach_import_snapshots, jsonb_array_elements(records) item WHERE dataset='scores'""").fetchone()[0]
    return {"snapshots":[{"desk":desk,"dataset":data,"captured_at":stamp.isoformat(),"source":source,
                          "count":count,"payload_bytes":size} for desk,data,stamp,source,count,size in rows],
            "unique_scored_handles":unique_handles,"relation_bytes":relation_bytes}


def task_workers(desk, task_id, *, include_workers=False):
    with connection() as db:
        row = db.execute("""SELECT captured_at, array(
                SELECT item FROM jsonb_array_elements(records) AS entries(item)
                WHERE item->>'task_id'=%s AND item->>'state'='working')
            FROM goldbach_import_snapshots WHERE desk=%s AND dataset='active_assignments'""",
                         (task_id, desk)).fetchone()
    if not row:
        return {"goldbach_working_count":None,"goldbach_snapshot_at":None}

    stamp, assignments = row
    ids_by_handle = {}
    for item in assignments:
        uid, handle = item.get("github_uid"), item.get("handle")
        if uid is not None and isinstance(handle, str) and handle:
            ids_by_handle[handle.casefold()] = uid
    workers = {}
    for item in assignments:
        handle = item.get("handle")
        handle = handle if isinstance(handle, str) and handle else None
        uid = item.get("github_uid")
        if uid is None and handle:
            uid = ids_by_handle.get(handle.casefold())
        if uid is None and not handle:
            continue
        key = ("github",uid) if uid is not None else ("handle",handle.casefold())
        if key not in workers or not workers[key]["github_handle"]:
            workers[key] = {"github_uid":uid,"github_handle":handle}
    result = {"goldbach_working_count":len(workers),"goldbach_snapshot_at":stamp.isoformat()}
    if include_workers:
        result["goldbach_workers"] = sorted(workers.values(),
            key=lambda item: ((item["github_handle"] or "").casefold(), item["github_uid"] or 0))
    return result


def browse(desk,dataset,limit,offset,handle=""):
    valid_desk(desk)
    if dataset not in PUBLIC|RESTRICTED or not 1 <= limit <= 100 or not 0 <= offset <= 50_000:
        raise ValueError("invalid_goldbach_import_query")
    if handle and not HANDLE.fullmatch(handle):
        raise ValueError("invalid_github_handle")
    with connection() as db:
        row = db.execute("""SELECT captured_at,source,records FROM goldbach_import_snapshots
            WHERE desk=%s AND dataset=%s""",(desk,dataset)).fetchone()
    if not row:
        return {"desk":desk,"dataset":dataset,"state":"not_imported","records":[]}
    stamp, source, records = row
    if handle:
        records = [item for item in records
                   if str(item.get("handle") or item.get("github_handle") or "").casefold()==handle.casefold()]
    return {"desk":desk,"dataset":dataset,"state":"snapshot","captured_at":stamp.isoformat(),"source":source,
            "total":len(records),"records":records[offset:offset+limit],
            "next_offset":offset+limit if offset+limit<len(records) else None}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action",choices=("public","private","measure"))
    command = parser.parse_args().action
    if command == "public":
        outcome = public_import()
        result = {"import":outcome,"summary":summary()}
    elif command == "private":
        contents = sys.stdin.buffer.read(MAX_DOCUMENT_BYTES+1)
        if len(contents)>MAX_DOCUMENT_BYTES:
            raise ValueError("goldbach_import_export_too_large")
        result = {"import":private_import(contents),"source_json_bytes":len(contents)}
    else:
        result = summary(include_restricted=True)
    result["process_peak_rss_kib"] = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print(json.dumps(result,ensure_ascii=False),flush=True)
