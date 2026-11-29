"""Use the official Goldbach Desk protocol without exposing member credentials."""

import gzip
import hashlib
import json
import re
import secrets
import struct
import time
import uuid
from contextlib import ExitStack
from pathlib import Path, PurePosixPath

import httpx
from cryptography.fernet import Fernet, InvalidToken
from psycopg.errors import UniqueViolation
from psycopg.types.json import Jsonb

import artifacts
from collaboration import connection
from integrations import MODULE, REFERENCE

SITE = "https://www.goldbach.tech"
UPLOAD_URL = f"{SITE}/submissions/upload"
CLAIM_TIMEOUT = 25
CLAIM_RECOVERY_TIMEOUT = 8
GIST_API = "https://api.github.com/gists"
KEY = Path("/run/ai4s-goldbach/key")
HANDLE = re.compile(r"[a-z0-9]+(?:-[a-z0-9]+)*", re.ASCII)
TASK = re.compile(r"L-[a-z0-9]+(?:-[a-z0-9]+)*", re.ASCII)
TOKEN = re.compile(r"[A-Za-z0-9_-]{43}", re.ASCII)
ID = re.compile(r"[a-f0-9]{40}", re.ASCII)
PASS = re.compile(r"u1\.([1-9][0-9]{0,18})\.([a-z0-9-]+)\.([0-9]{1,12})\.[a-f0-9]{64}", re.ASCII)
GIST = re.compile(r"(?:https://gist\.github\.com/(?:[A-Za-z0-9-]+/)?)?([a-f0-9]{32})/?", re.I | re.ASCII)
AGENT_LABEL = re.compile(r"[a-zA-Z0-9][a-zA-Z0-9 ._:/+\-]{0,95}", re.ASCII)
GIST_MARKER = "ai4s-account-link.txt"
MAX_LEAN_SIZE = 2 * 1024 * 1024
MAX_BUNDLE_SIZE = 128 * 1024 * 1024
KPROOF_MAGIC = b"KPRF\x01"
TERMINAL = {"accepted", "rejected", "released", "expired", "error"}
RELEASE_REASONS = {"abandoned", "does_not_elaborate", "exhausted", "hypothesis_too_weak", "missing_lemma",
                   "not_a_fit", "other", "out_of_time", "statement_seems_false", "superseded"}


class DeskError(ValueError):
    def __init__(self, message, *, http_status=None):
        super().__init__(message)
        self.http_status = http_status


def box():
    try:
        return Fernet(KEY.read_bytes().strip())
    except (OSError, ValueError) as exc:
        raise DeskError("goldbach_bridge_not_configured") from exc


def decrypt(cipher, encrypted):
    try:
        return cipher.decrypt(encrypted).decode()
    except InvalidToken as exc:
        raise DeskError("goldbach_bridge_credential_unreadable") from exc


def desk_url(desk, endpoint):
    if not re.fullmatch(r"[a-z0-9][a-z0-9-]{0,80}", desk):
        raise ValueError("invalid_desk")
    prefix = "" if desk == "goldbach" else f"/problems/{desk}"
    return f"{SITE}{prefix}/api/desk/{endpoint}"


def json_request(method, url, *, headers=None, payload=None, body=None, timeout=12):
    try:
        with httpx.Client(timeout=timeout, follow_redirects=False, trust_env=False) as client:
            with client.stream(method, url, headers=headers, json=payload, content=body) as response:
                result = bytearray()
                for part in response.iter_bytes(chunk_size=65536):
                    result.extend(part)
                    if len(result) > 512 * 1024:
                        raise DeskError("goldbach_response_too_large")
                status = response.status_code
    except DeskError:
        raise
    except (httpx.HTTPError, OSError, ValueError) as exc:
        raise DeskError("goldbach_upstream_unavailable") from exc
    try:
        data = json.loads(result)
        if not isinstance(data, dict):
            raise ValueError("expected_json_object")
    except ValueError as exc:
        if not 200 <= status < 300:
            raise DeskError(f"goldbach_upstream_http_{status}", http_status=status) from exc
        raise DeskError("goldbach_upstream_unavailable") from exc
    if not 200 <= status < 300:
        error = data.get("error", "")
        if isinstance(error, str) and re.fullmatch(r"[a-z][a-z0-9_]{0,65}", error):
            raise DeskError(f"goldbach_{error}", http_status=status)
        raise DeskError(f"goldbach_upstream_http_{status}", http_status=status)
    return data


def desk_call(desk, endpoint, payload, *, lease=None, contributor=None, timeout=None):
    headers = {"Accept": "application/json"}
    if lease:
        headers["Authorization"] = f"Bearer {lease}"
    if contributor:
        headers["X-Goldbach-Auth"] = contributor
    if timeout is None:
        timeout = CLAIM_TIMEOUT if endpoint == "claim" else 12
    return json_request("POST", desk_url(desk, endpoint), headers=headers, payload=payload, timeout=timeout)


def begin_link(owner, binding, handle):
    box()
    handle = handle.lower().strip()
    if len(handle) > 39 or not HANDLE.fullmatch(handle):
        raise ValueError("invalid_github_handle")
    remote = desk_call("goldbach", "auth-challenge", {"handle": handle})
    challenge, expiry = remote.get("challenge", ""), remote.get("expires_at")
    filename, proof = remote.get("filename"), remote.get("proof_text")
    if (remote.get("handle") != handle or not TOKEN.fullmatch(str(challenge)) or type(expiry) is not int
            or not isinstance(filename, str) or not re.fullmatch(r"[A-Za-z0-9_.-]{1,80}", filename)
            or filename == GIST_MARKER or not isinstance(proof, str) or not 1 <= len(proof) <= 512):
        raise DeskError("goldbach_invalid_identity_challenge")
    link_id, marker = uuid.uuid4(), f"AI4S account-link challenge {secrets.token_urlsafe(32)}"
    with connection() as db:
        db.execute("""INSERT INTO goldbach_link_challenges
            (owner,id,handle,challenge,expires_at,marker,binding_id) VALUES (%s,%s,%s,%s,%s,%s,%s)
            ON CONFLICT(owner) DO UPDATE SET id=excluded.id,handle=excluded.handle,
                challenge=excluded.challenge,expires_at=excluded.expires_at,marker=excluded.marker,
                binding_id=excluded.binding_id""",
                   (owner, link_id, handle, challenge, expiry, marker, binding))
    return {"link_id": str(link_id), "handle": handle, "expires_at": expiry,
            "gist_url": "https://gist.github.com/", "files": {filename: proof, GIST_MARKER: marker}}


def finish_link(owner, binding, link_id, gist):
    cipher = box()
    match = GIST.fullmatch(gist.strip()) if len(gist) <= 200 else None
    if not match:
        raise ValueError("invalid_gist_reference")
    gist_id = match[1].lower()
    with connection() as db:
        pending = db.execute("""SELECT handle,challenge,expires_at,marker FROM goldbach_link_challenges
            WHERE owner=%s AND id=%s AND binding_id=%s FOR UPDATE""", (owner, link_id, binding)).fetchone()
        if not pending or pending[2] <= time.time():
            raise ValueError("goldbach_identity_challenge_expired")
        handle, challenge, expiry, marker = pending
        proof = json_request("GET", f"{GIST_API}/{gist_id}", headers={"Accept": "application/vnd.github+json"})
        files = proof.get("files") or {}
        github = proof.get("owner") or {}
        if not isinstance(files, dict) or not isinstance(github, dict):
            raise DeskError("goldbach_invalid_identity_receipt")
        entry = files.get(GIST_MARKER) or {}
        uid = github.get("id")
        if (proof.get("public") is not False or proof.get("id") != gist_id or github.get("type") != "User"
                or str(github.get("login")).lower() != handle or type(uid) is not int or not 0 < uid < 2**63
                or not isinstance(entry, dict) or entry.get("truncated") is not False
                or entry.get("content") not in (marker, marker+"\n", marker+"\r\n")):
            raise ValueError("goldbach_gist_does_not_match_this_account")
        existing = db.execute("SELECT github_uid FROM goldbach_links WHERE owner=%s", (owner,)).fetchone()
        if existing and existing[0] != uid:
            raise ValueError("renew_with_the_same_github_account")
        reply = desk_call("goldbach", "auth-verify", {"handle": handle, "gist": gist_id,
                          "challenge": challenge, "expires_at": expiry})
        contributor = reply.get("contributor_pass", "")
        valid = PASS.fullmatch(str(contributor))
        if (not valid or reply.get("github_uid") != uid or reply.get("handle") != handle
                or int(valid[1]) != uid or valid[2] != handle or int(valid[3]) != reply.get("expires_at")
                or int(valid[3]) <= time.time()):
            raise DeskError("goldbach_invalid_contributor_receipt")
        try:
            linked = db.execute("""INSERT INTO goldbach_links(owner,github_uid,handle,contributor,expires_at)
                VALUES (%s,%s,%s,%s,%s)
                ON CONFLICT(owner) DO UPDATE SET handle=excluded.handle,contributor=excluded.contributor,
                    expires_at=excluded.expires_at WHERE goldbach_links.github_uid=excluded.github_uid
                RETURNING github_uid""",
                (owner, uid, handle, cipher.encrypt(contributor.encode()), int(valid[3]))).fetchone()
        except UniqueViolation as exc:
            raise ValueError("github_account_already_linked") from exc
        if not linked:
            raise ValueError("renew_with_the_same_github_account")
        active = db.execute("""SELECT id FROM bindings WHERE id=%s AND participant_id=%s
            AND revoked_at IS NULL AND expires_at>now() FOR UPDATE""", (binding, owner)).fetchone()
        if not active:
            raise ValueError("registration_and_binding_required")
        db.execute("""INSERT INTO github_verified_bindings(binding_id,github_uid) VALUES (%s,%s)
            ON CONFLICT(binding_id) DO UPDATE SET github_uid=excluded.github_uid""", (binding, uid))
        db.execute("DELETE FROM goldbach_link_challenges WHERE owner=%s AND id=%s", (owner, link_id))
    return {"github_uid": uid, "handle": handle, "expires_at": int(valid[3]), "linked": True}


def linked_identity(db, owner):
    row = db.execute("SELECT github_uid,handle,expires_at FROM goldbach_links WHERE owner=%s", (owner,)).fetchone()
    if row is None:
        return {"linked": False}
    uid, handle, expires = row
    return {"linked": True, "github_uid": uid, "handle": handle, "expires_at": expires,
            "contributor_active": expires > time.time()}


def contributor_pass(db, cipher, owner, expected_handle=None):
    link = db.execute("SELECT handle,contributor FROM goldbach_links WHERE owner=%s AND expires_at>extract(epoch FROM now())",
                      (owner,)).fetchone()
    if not link or expected_handle is not None and expected_handle != link[0]:
        raise ValueError("goldbach_link_or_renewal_required")
    return link[0], decrypt(cipher, link[1])


def package(data, token, candidates, kind):
    gap, lease = data.get("gap"), data.get("lease")
    if not isinstance(gap, dict) or not isinstance(lease, dict) or lease.get("token") != token or data.get("kind") != kind:
        raise DeskError("goldbach_invalid_claim_receipt")
    ident, statement, module = (gap.get(k) for k in ("id", "statement", "module"))
    imports = gap.get("imports", [])
    if (ident not in candidates or not isinstance(statement, str) or not statement
            or not isinstance(module, str) or not MODULE.fullmatch(module)
            or gap.get("file") != "lean/" + module.replace(".", "/") + ".lean"
            or not isinstance(imports, list) or any(not isinstance(i, str) or not MODULE.fullmatch(i) for i in imports)):
        raise DeskError("goldbach_invalid_frozen_task")
    return {"task_id": ident, "statement": statement, "statement_sha256": hashlib.sha256(statement.encode()).hexdigest(),
            "plain_statement": gap.get("plain_statement"), "module": module, "file": gap["file"], "imports": imports,
            "points_at_claim": gap.get("points"), "expires_at": lease.get("expires_at"),
            "active_claims": data.get("active_claims"), "pending_verifications": data.get("pending_verifications"),
            "discussion": data.get("discussion"), "route_id": data.get("route_id")}


def claim(owner, binding, desk, candidates, kind, request_id):
    if (not 1 <= len(candidates) <= 5 or len(set(candidates)) != len(candidates)
            or any(len(task) > 200 or not TASK.fullmatch(task) for task in candidates)
            or kind not in {"prove", "refute", "cut"}):
        raise ValueError("invalid_goldbach_shortlist_or_kind")
    desk_url(desk, "claim")
    cipher = box()
    with connection() as db:
        if not db.execute("SELECT 1 FROM catalogue_tasks WHERE desk=%s LIMIT 1", (desk,)).fetchone():
            raise ValueError("unknown_desk")
        prior = db.execute("SELECT 1 FROM goldbach_claims WHERE owner=%s AND request_id=%s",
                           (owner, request_id)).fetchone()
        if not prior:
            resolved_count = db.execute("""SELECT count(*) FROM catalogue_tasks
                WHERE desk=%s AND task_id=ANY(%s) AND upstream_verified""", (desk, candidates)).fetchone()[0]
            if resolved_count == len(candidates):
                raise ValueError("goldbach_candidates_already_resolved")
        handle, _ = contributor_pass(db, cipher, owner)
        db.execute("""INSERT INTO goldbach_claims(id,owner,binding_id,request_id,desk,kind,candidates,handle,lease)
            VALUES (%s,%s,%s,%s,%s,%s,%s,%s,%s) ON CONFLICT(owner,request_id) DO NOTHING""",
            (uuid.uuid4(), owner, binding, request_id, desk, kind, Jsonb(candidates), handle,
             cipher.encrypt(secrets.token_urlsafe(32).encode())))
    with connection() as db:
        claim_id, stored_desk, stored_kind, stored_candidates, handle, encrypted, receipt, released = db.execute(
            """SELECT id,desk,kind,candidates,handle,lease,package,released FROM goldbach_claims
                WHERE owner=%s AND request_id=%s FOR UPDATE""", (owner, request_id)).fetchone()
        if (desk, kind, candidates) != (stored_desk, stored_kind, stored_candidates):
            raise ValueError("goldbach_claim_request_conflict")
        if receipt is None:
            _, contributor = contributor_pass(db, cipher, owner, handle)
            token = decrypt(cipher, encrypted)
            selection = {"gap": candidates[0]} if len(candidates) == 1 else {"candidates": candidates}
            data = desk_call(desk, "claim", {**selection, "handle": handle, "kind": kind, "token": token},
                             contributor=contributor)
            receipt = package(data, token, candidates, kind)
            db.execute("UPDATE goldbach_claims SET package=%s WHERE id=%s", (Jsonb(receipt), claim_id))
    return {"claim_id": str(claim_id), "desk": desk, "kind": kind, "github_handle": handle,
            "state": "released" if released else "claimed", "repository": REFERENCE["repository"], **receipt}


def check_claim_before_retry(owner, request_id):
    """Read back the existing lease when the claim response did not arrive."""
    with connection() as db:
        row = db.execute("""SELECT desk,kind,candidates,handle,lease,package FROM goldbach_claims
            WHERE owner=%s AND request_id=%s""", (owner, request_id)).fetchone()
    if row is None:
        raise DeskError("goldbach_claim_not_found")
    desk, kind, candidates, handle, sealed, receipt = row
    if receipt is not None:
        return
    token = decrypt(box(), sealed)
    try:
        state = desk_call(desk, "status", {}, lease=token, timeout=CLAIM_RECOVERY_TIMEOUT)
    except DeskError as exc:
        if str(exc) == "goldbach_invalid_lease":
            return
        raise DeskError("goldbach_claim_retry_status_unavailable") from exc
    if state.get("gap") not in candidates or state.get("handle") != handle or state.get("kind") != kind:
        raise DeskError("goldbach_claim_status_mismatch")
    if state.get("state") != "working":
        raise DeskError("goldbach_claim_recovery_not_working")


def owned_claim(db, owner, claim_id, *, lock=False):
    query = "SELECT desk,kind,handle,lease,package,released FROM goldbach_claims WHERE owner=%s AND id=%s"
    row = db.execute(query + (" FOR UPDATE" if lock else ""),
                     (owner, claim_id)).fetchone()
    if not row or not row[4]:
        raise ValueError("goldbach_claim_not_found")
    return row


def list_claims(owner, desk, limit, offset):
    """Read saved claim receipts for one AI4S account."""
    if desk:
        desk_url(desk, "status")
    if not 1 <= limit <= 20 or not 0 <= offset <= 10000:
        raise ValueError("invalid_goldbach_claim_page")
    with connection() as db:
        rows = db.execute("""SELECT c.id,c.desk,c.kind,c.package,c.released,
                s.status->>'state',s.uploaded,j.phase
            FROM goldbach_claims c
            LEFT JOIN goldbach_submissions s ON s.claim_id=c.id
            LEFT JOIN lean_review_jobs j ON j.claim_id=c.id
            WHERE c.owner=%s AND c.package IS NOT NULL AND (%s='' OR c.desk=%s)
              AND NOT EXISTS (SELECT 1 FROM ai4s_task_work a WHERE a.owner=c.owner AND a.id=c.request_id)
            ORDER BY c.released,c.package->'expires_at' DESC NULLS LAST,c.id LIMIT %s OFFSET %s""",
                          (owner, desk, desk, limit + 1, offset)).fetchall()
    frozen = ("task_id", "statement", "statement_sha256", "module", "file", "imports", "points_at_claim", "expires_at")
    claims = [{"claim_id": str(claim_id), "desk": desk_name, "kind": kind, "released": released,
               "last_desk_state": state, "uploaded": bool(uploaded), "review_phase": phase,
               **{key: package.get(key) for key in frozen}}
              for claim_id, desk_name, kind, package, released, state, uploaded, phase in rows[:limit]]
    return {"claims": claims, "next_offset": offset + limit if len(rows) > limit else None}


def release(owner, claim_id, reason, *, allow_prepared=False, terminal_review=False):
    if reason not in RELEASE_REASONS:
        raise ValueError("invalid_goldbach_release_reason")
    with connection() as db:
        row = db.execute("""SELECT desk,kind,handle,lease,package,released,candidates
            FROM goldbach_claims WHERE owner=%s AND id=%s FOR UPDATE""", (owner, claim_id)).fetchone()
        if not row or row[4] is None and not allow_prepared:
            raise ValueError("goldbach_claim_not_found")
        desk, kind, handle, encrypted, receipt, released, candidates = row
        if not released:
            if db.execute("""SELECT 1 FROM goldbach_submissions WHERE claim_id=%s
                UNION ALL SELECT 1 FROM lean_review_jobs WHERE claim_id=%s AND (NOT %s OR phase<>'fallback_blocked')""", (claim_id,claim_id,terminal_review)).fetchone():
                raise ValueError("goldbach_submission_already_started")
            lease = decrypt(box(), encrypted)
            safe_to_close = False
            if receipt is None:
                try:
                    state = desk_call(desk, "status", {}, lease=lease, timeout=CLAIM_RECOVERY_TIMEOUT)
                except DeskError as exc:
                    if str(exc) != "goldbach_invalid_lease":
                        raise
                    safe_to_close = True
                else:
                    if state.get("gap") not in candidates or state.get("handle") != handle or state.get("kind") != kind:
                        raise DeskError("goldbach_claim_status_mismatch")
                    safe_to_close = state.get("state") in ("released", "expired")
                    if not safe_to_close and state.get("state") != "working":
                        raise ValueError("goldbach_submission_already_started")
            if not safe_to_close:
                try:
                    reply = desk_call(desk, "release", {"reason": reason}, lease=lease)
                except DeskError as exc:
                    if str(exc) not in {"goldbach_lease_released", "goldbach_lease_expired"}:
                        raise
                else:
                    if reply.get("released") is not True:
                        raise DeskError("goldbach_invalid_release_receipt")
            db.execute("UPDATE goldbach_claims SET released=true WHERE id=%s", (claim_id,))
    return {"claim_id": str(claim_id), "state": "released"}


def view_status(claim_id, row, *, stale=False):
    binding, source_version, proof_hash, reg_id, locked_points, uploaded, info, checked, queue = row
    official = info or {}
    desk_state = official.get("state")
    state = "awaiting_upload" if not uploaded and desk_state not in TERMINAL else desk_state or "submitted"
    return {"claim_id": str(claim_id), "submitting_binding_id": str(binding), "file_version": source_version,
            "proof_sha256": proof_hash, "submission_id": reg_id, "pr_number": None, "points_locked": locked_points, "uploaded": uploaded,
            "state": state, "desk_state": desk_state, "verification_source": SITE,
            "verdict": {"accepted": "passed", "rejected": "failed"}.get(desk_state),
            "checked_at": checked.isoformat() if checked else None, "refresh_failed": stale,
            "queue": queue, **{k: official[k] for k in ("run_id", "published_sha", "kernel_verified_at",
                                                        "finished_at", "diagnostic", "run_attempt", "check_id", "verification_stages")
                               if k in official}}


def submission_row(db, claim_id):
    return db.execute("""SELECT binding_id,source_version,proof_sha256,upstream_id,points_locked,uploaded,status,
        checked_at,queue FROM goldbach_submissions WHERE claim_id=%s FOR UPDATE""", (claim_id,)).fetchone()


def valid_stage_receipt(data):
    stages = data.get("verification_stages")
    if not isinstance(stages,dict) or set(stages) != {"kproof","source"}:
        return False
    if type(data.get("run_attempt")) is not int or data["run_attempt"] < 1:
        return False
    kproof, source = stages["kproof"], stages["source"]
    outcomes = ("not_run","passed","rejected","resource_limit")
    if kproof not in outcomes or source not in outcomes:
        return False
    if kproof in ("rejected","resource_limit"):
        return source == "not_run" and data["state"] == "rejected"
    if source in ("rejected","resource_limit"):
        return data["state"] == "rejected"
    return data["state"] == "accepted" and "passed" in (kproof,source)


def official_status(db, claim_id, task, desk, kind, handle, lease, row):
    data = desk_call(desk, "status", {}, lease=lease)
    state, verdict, remote_id, run_id = (data.get(name) for name in ("state", "verdict", "submission_id", "run_id"))
    published = data.get("published_sha")
    published_receipt = state == "accepted" and isinstance(published, str) and ID.fullmatch(published) and remote_id == published
    known_id = row[3]
    if (data.get("gap") != task or data.get("kind") != kind or data.get("handle") != handle
            or not isinstance(state, str) or state not in TERMINAL | {"working", "submitted", "checking", "kernel_verified"}
            or (remote_id is not None and (not isinstance(remote_id, str) or not ID.fullmatch(remote_id)))
            or (known_id is not None and known_id != remote_id and not published_receipt)
            or (state in {"accepted", "rejected"} and (remote_id is None or type(run_id) is not int or run_id <= 0
                or verdict != {"accepted":"ACCEPTED","rejected":"REJECTED"}[state]))):
        raise DeskError("goldbach_status_receipt_mismatch")
    points = data.get("points")
    if type(points) is not int or points < 0:
        points = None
    status = {"state": state, **{k: data[k] for k in ("run_id", "published_sha", "kernel_verified_at",
                                                      "finished_at", "diagnostic") if k in data}}
    for key in ("run_attempt", "check_id"):
        value = data.get(key)
        if type(value) is int and value > 0:
            status[key] = value
    if "verification_stages" in data and valid_stage_receipt(data):
        status["verification_stages"] = data["verification_stages"]
    registered = remote_id if not published_receipt else known_id
    received = bool(data.get("run_id")) or state in {"checking", "kernel_verified", "accepted", "rejected"}
    db.execute("""UPDATE goldbach_submissions SET status=%s,checked_at=now(),
        upstream_id=coalesce(upstream_id,%s),points_locked=coalesce(points_locked,%s),uploaded=(uploaded OR %s)
        WHERE claim_id=%s""", (Jsonb(status), registered, points, received, claim_id))
    return submission_row(db, claim_id)


def status(owner, claim_id):
    cipher = box()
    with connection() as db:
        desk, kind, handle, encrypted, receipt, released = owned_claim(db, owner, claim_id)
        row = submission_row(db, claim_id)
        if row is None:
            return {"claim_id": str(claim_id), "desk": desk, "kind": kind,
                    "state": "released" if released else "claimed", **receipt}
        if row[7] and time.time() - row[7].timestamp() < 15:
            return view_status(claim_id, row)
        try:
            row = official_status(db, claim_id, receipt["task_id"], desk, kind, handle, decrypt(cipher, encrypted), row)
        except DeskError:
            if row[6] is None and row[3] is None and not row[5]:
                raise
            return view_status(claim_id, row, stale=True)
        return view_status(claim_id, row)


def write_bundle(owner, receipt, source_version, kproof_version, output):
    with ExitStack() as files:
        filename, source, proof_hash, size = artifacts.read_file(owner, source_version, max_size=MAX_LEAN_SIZE)
        files.enter_context(source)
        if filename != PurePosixPath(receipt["file"]).name:
            raise ValueError("goldbach_assigned_proof_filename_required")
        proof = source.read()
        proof.decode("utf-8")
        if b"\0" in proof:
            raise ValueError("invalid_lean_source")
        kproof, kernel_hash, kernel_size = None, None, 0
        if kproof_version:
            name, kproof, kernel_hash, kernel_size = artifacts.read_file(owner, kproof_version)
            files.enter_context(kproof)
            if not name.endswith(".kproof"):
                raise ValueError("goldbach_kproof_file_required")
            if kproof.read(len(KPROOF_MAGIC)) != KPROOF_MAGIC:
                raise ValueError("goldbach_invalid_kproof_format")
            kproof.seek(0)
        with gzip.GzipFile(filename="", mode="wb", fileobj=output, mtime=0) as packed:
            packed.write(b"GBDL\x01")
            packed.write(struct.pack("<I", size))
            packed.write(proof)
            packed.write(struct.pack("<I", kernel_size))
            if kproof is not None:
                for part in artifacts.file_chunks(kproof):
                    packed.write(part)
    if output.tell() > MAX_BUNDLE_SIZE:
        raise ValueError("goldbach_bundle_too_large")
    return proof_hash, kernel_hash


def upload_bundle(data, output):
    if data.get("upload_url") != UPLOAD_URL:
        raise DeskError("goldbach_unapproved_upload_destination")
    ticket = data.get("upload_ticket")
    if not isinstance(ticket, str) or not re.fullmatch(r"[A-Za-z0-9_.=-]{1,12000}", ticket):
        raise DeskError("goldbach_invalid_upload_ticket")
    size = output.tell()
    output.seek(0)
    return json_request("PUT", UPLOAD_URL, timeout=105, body=artifacts.file_chunks(output),
                        headers={"Content-Type": "application/gzip", "Content-Length": str(size),
                                 "X-Goldbach-Upload-Ticket": ticket})


def submit(owner, binding, claim_id, source_version, kproof_version, request_id, agent):
    if any(not AGENT_LABEL.fullmatch(label) for label in agent.values()):
        raise ValueError("invalid_goldbach_agent_metadata")
    cipher = box()
    expected = artifacts.submission_key(request_id, source_version, kproof_version, agent)
    with connection() as db:
        desk, kind, handle, encrypted, receipt, released = owned_claim(db, owner, claim_id)
        if released:
            raise ValueError("goldbach_claim_released")
        previous = db.execute("""SELECT request_id,source_version,kproof_version,agent FROM goldbach_submissions
            WHERE claim_id=%s""", (claim_id,)).fetchone()
        if previous and artifacts.submission_key(*previous) != expected:
            raise ValueError("goldbach_submission_payload_frozen")
        row = submission_row(db, claim_id)
        if row and (row[5] or (row[6] and row[6]["state"] in TERMINAL)):
            return view_status(claim_id, row)
        from lean_review import approval_for_upload
        approval_for_upload(db,owner,claim_id,expected)
        contributor_pass(db, cipher, owner, handle)
    with artifacts.transfer_file() as bundle:
        proof_hash, kernel_hash = write_bundle(owner, receipt, source_version, kproof_version, bundle)
        with connection() as db:
            if owned_claim(db, owner, claim_id, lock=True)[5]:
                raise ValueError("goldbach_claim_released")
            db.execute("""INSERT INTO goldbach_submissions
                (claim_id,binding_id,request_id,source_version,kproof_version,proof_sha256,agent) VALUES (%s,%s,%s,%s,%s,%s,%s)
                ON CONFLICT(claim_id) DO NOTHING""",
                       (claim_id, binding, request_id, source_version, kproof_version, proof_hash, Jsonb(agent)))
        problem = None
        with connection() as db:
            row = submission_row(db, claim_id)
            pinned = db.execute("""SELECT request_id,source_version,kproof_version,agent FROM goldbach_submissions
                WHERE claim_id=%s""", (claim_id,)).fetchone()
            if expected != artifacts.submission_key(*pinned) or row[2] != proof_hash:
                raise ValueError("goldbach_submission_payload_frozen")
            if row[5] or (row[6] and row[6]["state"] in TERMINAL):
                return view_status(claim_id, row)
            _, contributor = contributor_pass(db, cipher, owner, handle)
            lease = decrypt(cipher, encrypted)
            row = official_status(db, claim_id, receipt["task_id"], desk, kind, handle, lease, row)
            if row[5] or row[6]["state"] in TERMINAL:
                return view_status(claim_id, row)
            data = desk_call(desk, "submit", {"source_sha256": proof_hash, "kproof_sha256": kernel_hash, "agent": agent},
                             lease=lease, contributor=contributor)
            upstream_id, points = data.get("submission_id", ""), data.get("points")
            if (data.get("private") is not True or not ID.fullmatch(str(upstream_id)) or row[3] not in (None, upstream_id)
                    or type(points) is not int or points < 0):
                raise DeskError("goldbach_invalid_submission_receipt")
            db.execute("""UPDATE goldbach_submissions SET upstream_id=%s,points_locked=%s WHERE claim_id=%s""",
                       (upstream_id, points, claim_id))
            # CI can contact the member pool as soon as it persists the upload.
            # Commit the bridge identity first, then serialize actual upload retries.
            db.commit()
            row = submission_row(db,claim_id)
            if row[5] or (row[6] and row[6]["state"] in TERMINAL):
                return view_status(claim_id,row)
            try:
                if kernel_hash and type(data.get("throttled")) is not bool:
                    raise DeskError("goldbach_fast_track_eligibility_unknown")
                uploaded = upload_bundle(data, bundle)
                if uploaded.get("accepted") is not True or uploaded.get("submission_id") != upstream_id:
                    raise DeskError("goldbach_upload_receipt_mismatch")
            except DeskError as exc:
                problem = exc
            else:
                queue = "fast_track" if uploaded.get("fast_track") is True else "standard"
                db.execute("""UPDATE goldbach_submissions SET uploaded=true,status=NULL,checked_at=NULL,
                    last_attempt=now(),queue=%s
                    WHERE claim_id=%s""", (queue, claim_id))
            row = submission_row(db, claim_id)
        if problem:
            raise problem
        return view_status(claim_id, row)


def sync_pending(accepted=None):
    """Refresh our submissions only. Reuse the same lease and never retry an upload in the worker."""
    with connection() as db:
        candidates = db.execute("""SELECT c.id,c.owner,c.desk FROM goldbach_submissions s JOIN goldbach_claims c ON c.id=s.claim_id
            WHERE s.created_at>now()-interval '2 days' AND (s.upstream_id IS NOT NULL OR s.uploaded)
            AND (s.last_attempt IS NULL OR s.last_attempt<now()-interval '2 minutes')
            AND (s.status IS NULL OR s.status->>'state' IN ('working','submitted','checking','kernel_verified')
                 OR (s.status->>'state'='accepted' AND s.status->>'published_sha' IS NULL))
            ORDER BY s.last_attempt NULLS FIRST LIMIT 12""").fetchall()
    errors = 0
    for claim_id, owner, desk in candidates:
        with connection() as db:
            db.execute("UPDATE goldbach_submissions SET last_attempt=now() WHERE claim_id=%s", (claim_id,))
        try:
            verdict = status(owner, claim_id)
            refresh_failed = verdict.get("refresh_failed", False)
            errors += int(refresh_failed)
            if accepted is not None and not refresh_failed and verdict.get("verdict") == "passed":
                key = (owner, desk)
                finished = verdict.get("finished_at")
                accepted[key] = max(accepted.get(key, 0), finished if type(finished) is int else 0)
        except DeskError:
            errors += 1
    return {"checked": len(candidates), "refresh_errors": errors}


def exchange_ci_receipts(after, receipts):
    """Private CI service exchange, confined to submissions known to this installation."""
    from lean_review import settle_comparable_ci_receipt

    if (not isinstance(after, str) or after and not ID.fullmatch(after)
            or not isinstance(receipts, list) or len(receipts) > 32):
        raise ValueError("invalid_ci_exchange")
    with connection() as db:
        for item in receipts:
            if not isinstance(item, dict) or not {"submission_id","run_id","run_attempt","verdict"} <= item.keys():
                raise ValueError("invalid_ci_receipt")
            if item.keys() - {"submission_id","run_id","run_attempt","verdict","verification_stages","task_id","kind",
                              "module","github_pr","publication","settlement"}:
                raise ValueError("invalid_ci_receipt")
            sid, run, attempt = item["submission_id"], item["run_id"], item["run_attempt"]
            verdict = item["verdict"]
            if (not isinstance(sid, str) or not ID.fullmatch(sid) or type(run) is not int or not 0 < run < 2**63
                    or type(attempt) is not int or not 0 < attempt < 2**31 or verdict not in ("ACCEPTED","REJECTED","ERROR")):
                raise ValueError("invalid_ci_receipt")
            expected = db.execute("""SELECT c.package->>'task_id',c.kind,c.package->>'module','legacy',NULL::jsonb
                FROM goldbach_submissions s JOIN goldbach_claims c ON c.id=s.claim_id
                WHERE s.upstream_id=%s UNION ALL SELECT a.task_id,'prove',a.package->>'module','direct',NULL::jsonb
                FROM lean_review_jobs j JOIN ai4s_task_work a ON a.id=j.activity_id WHERE j.direct_submission_id=%s
                AND j.ci_received_at IS NOT NULL UNION ALL
                SELECT w.descriptor->>'task_id',w.descriptor->>'kind',w.descriptor->>'module','web',w.descriptor->'github_pr'
                FROM goldbach_web_intakes w JOIN lean_review_jobs j ON j.web_submission_id=w.submission_id
                WHERE w.submission_id=%s AND j.phase='pool_passed'""", (sid,sid,sid)).fetchall()
            if len(expected)!=1:
                raise ValueError("unknown_ci_submission")
            target = expected[0]
            if item.get("github_pr")!=target[4]:
                raise ValueError("ci_pr_revision_mismatch")
            fields = ("task_id","kind","module")
            if verdict == "ERROR":
                if any(f in item for f in (*fields,"verification_stages")):
                    raise ValueError("invalid_ci_failure")
            elif tuple(item.get(f) for f in fields) != target[:3]:
                raise ValueError("ci_task_mismatch")
            if target[3]=="direct" and verdict=="ACCEPTED" and item.get("verification_stages")!={"source":"passed","kproof":"passed"}:
                raise ValueError("ci_full_verification_required")
            if "verification_stages" in item and not valid_stage_receipt({**item,"state":verdict.lower()}):
                raise ValueError("invalid_ci_verification_stages")
            publication = item.get("publication")
            if "publication" in item:
                if (target[3] != "direct" or verdict != "ACCEPTED" or not isinstance(publication,dict)
                        or set(publication) not in ({"commit_sha"},{"commit_sha","check_id"})
                        or not isinstance(publication["commit_sha"],str) or not ID.fullmatch(publication["commit_sha"])
                        or ("check_id" in publication and
                            (type(publication["check_id"]) is not int or not 0 < publication["check_id"] < 2**53))):
                    raise ValueError("invalid_ci_publication")
            settlement = item.get("settlement")
            if "settlement" in item:
                if (target[3] != "direct" or verdict != "ACCEPTED"
                        or not isinstance(settlement,dict) or settlement.keys() != {"points","credit"}
                        or type(settlement["points"]) is not int or not 0 <= settlement["points"] < 2**31
                        or settlement["credit"] not in {"credited","already_resolved"}
                        or (settlement["credit"] == "already_resolved" and settlement["points"])):
                    raise ValueError("invalid_ci_settlement")
            verdict_item = {key:value for key,value in item.items() if key not in ("publication","settlement")}
            db.execute("""INSERT INTO goldbach_ci_receipts (run_id,run_attempt,submission_id,receipt,legacy_id,direct_id,web_id)
                       VALUES (%s,%s,%s,%s,%s,%s,%s) ON CONFLICT DO NOTHING""",
                       (run,attempt,sid,Jsonb(verdict_item),sid if target[3]=="legacy" else None,sid if target[3]=="direct" else None,
                        sid if target[3]=="web" else None))
            existing = db.execute("SELECT receipt FROM goldbach_ci_receipts WHERE run_id=%s AND run_attempt=%s",
                                  (run,attempt)).fetchone()[0]
            if existing != verdict_item:
                raise ValueError("ci_receipt_conflict")
            if publication is not None and not db.execute(
                    """UPDATE goldbach_ci_receipts SET publication=%s WHERE run_id=%s AND run_attempt=%s
                    AND (publication IS NULL OR publication=%s) RETURNING run_id""",
                    (Jsonb(publication),run,attempt,Jsonb(publication))).fetchone():
                raise ValueError("ci_receipt_conflict")
            if settlement is not None and not db.execute(
                    """UPDATE goldbach_ci_receipts SET settlement=%s WHERE run_id=%s AND run_attempt=%s
                    AND (settlement IS NULL OR settlement=%s) RETURNING run_id""",
                    (Jsonb(settlement),run,attempt,Jsonb(settlement))).fetchone():
                raise ValueError("ci_receipt_conflict")
            settle_comparable_ci_receipt(db, verdict_item)
        pending = db.execute("""SELECT upstream_id FROM goldbach_submissions
            WHERE upstream_id>%s UNION SELECT direct_submission_id FROM lean_review_jobs
            WHERE ci_received_at IS NOT NULL AND direct_submission_id>%s UNION SELECT web_submission_id FROM lean_review_jobs
            WHERE phase='pool_passed' AND web_submission_id>%s ORDER BY 1 LIMIT 33""", (after,after,after)).fetchall()
    ids = [v[0] for v in pending[:32]]
    return {"stored_or_replayed":len(receipts), "submissions":ids, "next_after":ids[-1] if len(pending)>32 else None}


def direct_receipts(owner, submission_id, binding=None):
    if not isinstance(submission_id,str) or not ID.fullmatch(submission_id):
        raise ValueError("invalid_ci_submission")
    with connection() as db:
        row = db.execute("""WITH owned AS (
            SELECT s.upstream_id AS legacy_id,NULL::text AS direct_id,NULL::text AS web_id FROM goldbach_submissions s
            JOIN goldbach_claims c ON c.id=s.claim_id WHERE c.owner=%s AND s.upstream_id=%s
            UNION ALL SELECT NULL::text,direct_submission_id,NULL::text FROM lean_review_jobs
            WHERE owner=%s AND direct_submission_id=%s UNION ALL
            SELECT NULL::text,NULL::text,w.submission_id FROM goldbach_web_intakes w
            JOIN goldbach_links l ON l.github_uid=(w.descriptor->>'contributor_uid')::bigint
            JOIN github_verified_bindings vb ON vb.github_uid=l.github_uid
            WHERE l.owner=%s AND vb.binding_id=%s AND w.submission_id=%s)
            SELECT r.receipt,r.received_at,r.publication,r.settlement FROM owned o LEFT JOIN goldbach_ci_receipts r
            ON r.legacy_id=o.legacy_id OR r.direct_id=o.direct_id OR r.web_id=o.web_id
            ORDER BY r.run_id DESC NULLS LAST,r.run_attempt DESC NULLS LAST LIMIT 1""",
            (owner,submission_id,owner,submission_id,owner,binding,submission_id)).fetchone()
        if not row:
            raise ValueError("unknown_ci_submission")
    return {"submission_id":submission_id,"verification_source":"goldbach_ci_outbox",
            "receipt":row[0],"received_at":row[1].isoformat() if row[1] else None,
            "publication":row[2],"settlement":row[3]}


def recovery_scope(owner, binding, desk, task_id, kind):
    if not TASK.fullmatch(task_id) or kind not in {"prove","refute"}:
        raise ValueError("invalid_goldbach_recovery_scope")
    desk_url(desk,"status")
    from lean_review import verified_contributor
    with connection() as db:
        _,handle = verified_contributor(db,owner,binding)
    return {"handle":handle,"gap":task_id,"kind":kind}


def restore_claim(owner,binding,desk,task_id,kind,lease_token):
    scope = recovery_scope(owner,binding,desk,task_id,kind)
    if not TOKEN.fullmatch(lease_token):
        raise ValueError("invalid_goldbach_lease")
    cipher = box()
    with connection() as db:
        db.execute("SELECT id FROM participants WHERE id=%s FOR NO KEY UPDATE",(owner,))
        handle, contributor = contributor_pass(db,cipher,owner,scope["handle"])
        rows = db.execute("""SELECT id,lease,package,released,request_id FROM goldbach_claims
            WHERE owner=%s AND desk=%s AND kind=%s AND candidates @> %s::jsonb""", (owner,desk,kind,json.dumps([task_id]))).fetchall()
        for claim_id,encrypted,package_data,released,request_id in rows:
            if decrypt(cipher,encrypted)==lease_token and package_data:
                activity = db.execute("SELECT work_no FROM ai4s_task_work WHERE owner=%s AND id=%s",(owner,request_id)).fetchone()
                if activity and activity[0]:
                    artifacts.publish_number(artifacts.work_key(activity[0]))
                return {"claim_id":str(request_id if activity else claim_id),"official_claim_id":str(claim_id),
                        "work_no":artifacts.work_label(activity[0]) if activity and activity[0] else None,
                        "kind":kind,"desk":desk,"state":"released" if released else "claimed",**package_data}
        state = desk_call(desk,"status",{},lease=lease_token)
        if any(state.get(key)!=value for key,value in scope.items()) or state.get("state")!="working":
            raise ValueError("goldbach_lease_not_owned_or_not_working")
        answer=desk_call(desk,"claim",{**scope,"token":lease_token},contributor=contributor)
        receipt=package(answer,lease_token,[task_id],kind)
        from task_work import activity
        current=db.execute("""SELECT id,work_no,package FROM ai4s_task_work WHERE owner=%s
            AND desk=%s AND task_id=%s AND ended_at IS NULL FOR UPDATE""",(owner,desk,task_id)).fetchone()
        if current:
            activity_id,number,prior=current
            if (any(prior.get(field)!=receipt[field] for field in ("statement_sha256","module","file","imports"))
                    or prior.get("kind","prove")!=kind or activity(db,owner,activity_id)["submitted"]):
                raise ValueError("existing_activity_conflicts_with_recovered_lease")
        else:
            activity_id=uuid.uuid4()
            number=artifacts.insert_work(db,owner,task_id,"",activity_id,"goldbach")[0]
            db.execute("""INSERT INTO ai4s_task_work(id,owner,desk,task_id,statement_sha256,package,work_no)
                VALUES (%s,%s,%s,%s,%s,%s,%s)""",(activity_id,owner,desk,task_id,receipt["statement_sha256"],
                Jsonb({**receipt,"kind":kind}),number))
        claim_id=uuid.uuid4()
        db.execute("""INSERT INTO goldbach_claims(id,owner,binding_id,request_id,desk,kind,candidates,handle,lease,package)
            VALUES (%s,%s,%s,%s,%s,%s,%s,%s,%s,%s)""",(claim_id,owner,binding,activity_id,desk,kind,
            Jsonb([task_id]),handle,cipher.encrypt(lease_token.encode()),Jsonb(receipt)))
    artifacts.publish_number(artifacts.work_key(number))
    return {"claim_id":str(activity_id),"official_claim_id":str(claim_id),"work_no":artifacts.work_label(number),
            "kind":kind,"desk":desk,"state":"claimed",**receipt}
