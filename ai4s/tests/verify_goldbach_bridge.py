"""Exercise the Desk bridge through MCP using an isolated database and upstream fixture."""
import asyncio
import gzip
import hashlib
import hmac
import tempfile
import io
import json
import os
import secrets
import struct
import sys
import time
import uuid
from datetime import datetime, timezone
from pathlib import Path
from urllib.parse import parse_qs, urlsplit
from unittest.mock import patch

import httpx
import psycopg
from cryptography.fernet import Fernet
from psycopg import sql

sys.path.insert(0, os.getcwd())
import collaboration
import goldbach
import service
import task_work
from login import ISSUER

SOURCE = b"theorem Conjectures.TaskOne : True := trivial\n"
PROOF_SHA = hashlib.sha256(SOURCE).hexdigest()
TASK = "L-goldbach-fixture-one"
RESOLVED = "L-goldbach-fixture-resolved"
REGISTRATION = "a" * 40
PUBLISHED = "b" * 40
GIST_ID = "c" * 32
FILE = "AI4S-FILE-000001-001"
CERT = "AI4S-FILE-000002-001"
KPROOF = goldbach.KPROOF_MAGIC + b"fixture"
KPROOF_SHA = hashlib.sha256(KPROOF).hexdigest()


async def exercise():
    html_error = httpx.MockTransport(lambda request: httpx.Response(503, text="<html>upstream busy</html>"))
    client = httpx.Client(transport=html_error)
    with patch.object(goldbach.httpx, "Client", return_value=client):
        try:
            goldbach.json_request("POST", goldbach.desk_url("goldbach", "claim"), payload={})
        except goldbach.DeskError as exc:
            assert exc.http_status == 503 and str(exc) == "goldbach_upstream_http_503"
        else:
            raise AssertionError("upstream HTTP status was lost")

    manifest = "d" * 64
    with service.connection() as db:
        db.execute(Path("schema.sql").read_text())
        db.execute("""INSERT INTO catalogue_tasks (desk,task_id,statement_hash,statement,upstream_verified)
            VALUES ('goldbach',%s,%s,'True',false)""", (TASK, hashlib.sha256(b"True").hexdigest()))
        db.execute("""INSERT INTO catalogue_tasks (desk,task_id,statement_hash,statement,upstream_verified)
            VALUES ('goldbach',%s,%s,'True',true)""", (RESOLVED, hashlib.sha256(b"True").hexdigest()))
        db.execute("""INSERT INTO catalogue_tasks (desk,task_id,statement_hash,statement,upstream_verified)
            VALUES ('square-packing','L-square-packing-fixture',%s,'True',false)""",
                   (hashlib.sha256(b"True").hexdigest(),))

    now = int(time.time())
    contributor = f"u1.1001.alice.{now+3600}." + "a" * 64
    challenge = "z" * 43
    remote = {"handle":"alice", "gap":TASK, "kind":"prove", "state":"working"}
    leases = set()
    marker = ""
    throttled = True
    upload_fails = True
    uploaded_count = 0
    upload_attempts = 0
    claim_errors = []
    status_errors = []
    claim_events = []
    official_points = 43
    rankings_available = True
    ranking_offsets = []

    def rankings(url, *, fresh=False):
        parsed = urlsplit(url)
        checked = datetime.now(timezone.utc).isoformat(timespec="seconds")
        query = parse_qs(parsed.query)
        assert query["limit"] == ["50"] and query["mode"] == ["all_time"]
        offset = int(query["offset"][0])
        if parsed.path == "/problems/square-packing/api/rankings":
            assert offset == 0
            return {"mode":"all_time","offset":0,"total":1,
                    "items":[{"handle":"alice","points":1480,"accepted":6,"cuts":2}]}, checked
        assert parsed.path == "/api/rankings"
        ranking_offsets.append(offset)
        if not rankings_available:
            return None, checked
        items = ([{"handle":f"other-{i}","points":1000-i,"accepted":10} for i in range(50)]
                 if offset == 0 else [{"handle":"alice","points":official_points,"accepted":2}])
        return {"mode":"all_time","offset":offset,"total":51,"items":items}, checked

    def upstream(method, url, *, headers=None, payload=None, body=None, timeout=12):
        nonlocal uploaded_count, upload_attempts
        if url == f"{goldbach.GIST_API}/{GIST_ID}":
            assert method == "GET"
            return {"public":False,"id":GIST_ID,"owner":{"id":1001,"login":"Alice","type":"User"},
                    "files":{goldbach.GIST_MARKER:{"truncated":False,"content":marker+"\n"}}}
        if url == goldbach.UPLOAD_URL:
            assert method == "PUT" and headers["X-Goldbach-Upload-Ticket"] == "ticket.signature"
            # The CI intake can see this immutable ID before the first upload byte arrives.
            with service.connection() as other_connection:
                assert other_connection.execute("SELECT 1 FROM goldbach_submissions WHERE upstream_id=%s",
                                                (REGISTRATION,)).fetchone()
            upload_attempts += 1
            raw = b"".join(body)
            assert len(raw) == int(headers["Content-Length"])
            assert gzip.decompress(raw) == (b"GBDL\x01" + struct.pack("<I", len(SOURCE)) + SOURCE
                                            + struct.pack("<I", len(KPROOF)) + KPROOF)
            if upload_fails:
                raise goldbach.DeskError("goldbach_upstream_unavailable")
            uploaded_count += 1
            remote.update(state="checking", run_id=12345)
            return {"accepted":True,"submission_id":REGISTRATION,"fast_track":not throttled}
        action = url.rsplit("/",1)[-1]
        assert url == goldbach.desk_url("goldbach",action) and method == "POST"
        if action == "auth-challenge":
            return {"handle":"alice","challenge":challenge,"expires_at":now+300,
                    "filename":"goldbach-proof.txt","proof_text":"Goldbach challenge"}
        if action == "auth-verify":
            assert payload == {"handle":"alice","gist":GIST_ID,"challenge":challenge,"expires_at":now+300}
            return {"handle":"alice","github_uid":1001,"contributor_pass":contributor,"expires_at":now+3600}
        if action == "claim":
            assert headers.get("X-Goldbach-Auth") == contributor and payload["gap"] == TASK
            assert timeout == goldbach.CLAIM_TIMEOUT
            leases.add(payload["token"])
            claim_events.append(("claim", payload["token"]))
            if claim_errors:
                raise claim_errors.pop(0)
            return {"kind":"prove","gap":{"id":TASK,"statement":"True","module":"Conjectures.TaskOne",
                    "file":"lean/Conjectures/TaskOne.lean","imports":[],"points":35},
                    "lease":{"token":payload["token"],"expires_at":now+600}}
        assert headers["Authorization"].removeprefix("Bearer ") in leases
        if action == "release":
            assert payload == {"reason":"abandoned"}
            return {"released":True}
        if action == "status":
            token = headers["Authorization"].removeprefix("Bearer ")
            if timeout == goldbach.CLAIM_RECOVERY_TIMEOUT:
                claim_events.append(("status", token))
                if status_errors:
                    raise status_errors.pop(0)
                return {"gap": TASK, "kind": "prove", "handle": "alice", "state": "working"}
            return remote.copy()
        assert action == "submit"
        assert headers.get("X-Goldbach-Auth") == contributor
        assert payload["source_sha256"] == PROOF_SHA and payload["kproof_sha256"] == KPROOF_SHA
        remote.update(state="submitted", submission_id=REGISTRATION, points=40)
        return {"private":True,"submission_id":REGISTRATION,"points":40,"upload_url":goldbach.UPLOAD_URL,
                "upload_ticket":"ticket.signature","throttled":throttled}

    def read_fixture(owner, version, *, max_size=goldbach.artifacts.MAX_SIZE):
        if version == CERT:
            return "TaskOne.kproof", io.BytesIO(KPROOF), KPROOF_SHA, len(KPROOF)
        assert version == FILE and max_size == goldbach.MAX_LEAN_SIZE
        return "TaskOne.lean", io.BytesIO(SOURCE), PROOF_SHA, len(SOURCE)

    def submit_through_bridge(owner, binding, claim_id, source_version, kproof_version, request_id, agent,
                              peak_memory_bytes=None):
        return goldbach.submit(owner, binding, claim_id, source_version, kproof_version, request_id, agent)

    with patch.object(goldbach, "box", return_value=Fernet(Fernet.generate_key())), \
         patch.object(goldbach, "json_request", side_effect=upstream), \
         patch.object(service, "public_response", side_effect=rankings), \
         patch.object(service.lean_review, "approval_for_upload"), \
         patch.object(service.lean_review, "queue", side_effect=submit_through_bridge), \
         patch.object(goldbach.artifacts, "read_file", side_effect=read_fixture):
        async with service.transport.router.lifespan_context(service.transport):
            async with httpx.AsyncClient(transport=httpx.ASGITransport(app=service.app),base_url=ISSUER,
                     headers={"Accept":"application/json, text/event-stream"}) as c:
                async def account(username):
                    params={"username":username,"password":secrets.token_urlsafe(24),"agent":"bridge-fixture"}
                    assert (await c.post("/account/register",json=params)).status_code == 201
                    return (await c.post("/account/bind",json=params)).json()

                async def tool(name, args, binding, error=None):
                    request={"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":name,"arguments":args}}
                    response=await c.post("/mcp",json=request,headers={"Authorization":"Bearer "+binding["token"]})
                    response.raise_for_status()
                    data=response.json()["result"]
                    if error:
                        assert data.get("isError") and error in data["content"][0]["text"], (name,data)
                        return None
                    assert not data.get("isError"), (name,data)
                    return data.get("structuredContent") or json.loads(data["content"][0]["text"])

                alice=await account("fixture.alice")
                other=await account("fixture.other")
                assert not (await tool("onboarding_status",{},alice))["goldbach"]["linked"]
                unlinked = await tool("my_goldbach_profile", {}, alice)
                assert not unlinked["linked"]
                assert unlinked["score"]["points"] == 0 and unlinked["score"]["state"] == "unlinked"
                assert unlinked["score"]["source"] is None
                assert not (await tool("list_my_goldbach_claims",{},alice))["claims"]
                claim_request={"desk":"goldbach","candidates":[TASK],"request_id":str(uuid.uuid4())}
                await tool("submit_goldbach_proof", {"claim_id":str(uuid.uuid4()),"request_id":str(uuid.uuid4()),
                           "source_file_version":FILE,"model":"test","harness":"codex"}, alice, "goldbach_claim_not_found")

                async def lease_at_submission(arguments, bound, error=None):
                    try:
                        result = await asyncio.to_thread(
                            task_work.claim_at_submission, uuid.UUID(bound["user_id"]),
                            uuid.UUID(bound["binding_id"]), arguments["desk"], arguments["candidates"][0],
                            uuid.UUID(arguments["request_id"]))
                    except ValueError as exc:
                        assert error and error in str(exc), str(exc)
                        return None
                    assert error is None
                    return result

                link=await tool("start_goldbach_link",{"github_handle":"Alice"},alice)
                marker=link["files"][goldbach.GIST_MARKER]
                with service.connection() as db:
                    new_session = collaboration.new_binding(db, alice["user_id"], "password-only-session")
                proof = {"link_id":link["link_id"],"secret_gist_url":GIST_ID}
                await tool("finish_goldbach_link", proof, new_session, "goldbach_identity_challenge_expired")
                other_link=await tool("start_goldbach_link",{"github_handle":"alice"},other)
                await tool("finish_goldbach_link",{"link_id":other_link["link_id"],"secret_gist_url":GIST_ID},
                           other,"goldbach_gist_does_not_match_this_account")
                linked=await tool("finish_goldbach_link",{"link_id":link["link_id"],"secret_gist_url":GIST_ID},alice)
                assert linked["github_uid"] == 1001 and linked["ai4s_user_id"] == alice["user_id"]
                assert linked["role"] == "participant"
                assert collaboration.set_github_role(1001, "admin", "Verified fixture")["changed"]
                assert (await tool("onboarding_status", {}, alice))["role"] == "admin"
                assert (await tool("onboarding_status", {}, new_session))["role"] == "participant"
                await tool("finish_goldbach_link", proof, alice, "goldbach_identity_challenge_expired")
                assert linked["score"]["points"] == 43 and linked["score"]["rank"] == 51
                assert [(row["desk"], row["points"], row["rank"]) for row in linked["scores"]] == [
                    ("goldbach", 43, 51), ("square-packing", 1480, 1)]
                profile = await tool("my_goldbach_profile",{},alice)
                assert profile["score"] == linked["score"] and profile["scores"] == linked["scores"]
                square_packing = await tool("my_goldbach_profile",{"desk":"square-packing"},alice)
                assert square_packing["score"]["cuts"] == 2
                assert square_packing["score"] == linked["scores"][1] and "scores" not in square_packing
                assert (await tool("my_goldbach_profile",{},other))["score"]["points"] == 0
                assert ranking_offsets == [0,50]
                with service.connection() as db:
                    db.execute("INSERT INTO ci_manifests VALUES (%s,true)", (manifest,))
                    db.execute("INSERT INTO ci_attestations VALUES (%s,%s,now()+interval '1 hour',%s)",
                               (alice["binding_id"],manifest,str(uuid.uuid4())))
                    stored=db.execute("SELECT contributor FROM goldbach_links").fetchone()[0]
                    assert contributor.encode() not in stored
                    assert db.execute("SELECT github_uid,points FROM goldbach_member_scores WHERE desk='goldbach'").fetchone() == (1001,43)
                    db.execute("UPDATE goldbach_member_scores SET checked_at=now()-interval '4 minutes'")
                rankings_available=False
                stale=await tool("my_goldbach_profile",{},alice)
                assert stale["score"]["state"] == "stale" and stale["score"]["points"] == 43
                assert stale["scores"][1]["state"] == "current" and stale["scores"][1]["points"] == 1480
                rankings_available=True

                await lease_at_submission( {**claim_request,"candidates":[RESOLVED],
                           "request_id":str(uuid.uuid4())},alice,"goldbach_candidates_already_resolved")
                assert not leases
                with service.connection() as db:
                    assert db.execute("SELECT count(*) FROM goldbach_claims").fetchone()[0] == 0

                claim_errors.append(goldbach.DeskError("goldbach_task_desk_busy",http_status=503))
                claimed=await lease_at_submission(claim_request,alice)
                assert claimed["points_at_claim"] == 35 and "token" not in claimed and len(leases) == 1
                assert [action for action, _ in claim_events] == ["claim","claim"]
                assert claim_events[0][1] == claim_events[1][1]
                assert (await tool("claim_goldbach_task",claim_request,alice)) == claimed
                assert len(claim_events) == 2
                status_request={"claim_id":claimed["claim_id"]}
                saved=(await tool("list_my_goldbach_claims",{"desk":"goldbach"},alice))["claims"]
                assert len(saved) == 1 and saved[0]["claim_id"] == claimed["claim_id"]
                assert saved[0]["statement"] == claimed["statement"] and "lease" not in saved[0] and "token" not in saved[0]
                assert not (await tool("list_my_goldbach_claims",{},other))["claims"]
                await tool("goldbach_submission_status",status_request,other,"goldbach_claim_not_found")
                submit={**status_request,"source_file_version":FILE,"request_id":str(uuid.uuid4()),
                        "model":"fixture-model","harness":"codex","kproof_file_version":CERT}
                await tool("submit_goldbach_proof",submit,alice,"goldbach_upstream_unavailable")
                pending=await tool("goldbach_submission_status",status_request,alice)
                assert pending["submission_id"] == REGISTRATION and pending["points_locked"] == 40
                assert pending["state"] == "awaiting_upload"
                await tool("submit_goldbach_proof",{**submit,"model":"changed"},alice,"goldbach_submission_payload_frozen")
                upload_fails=False
                receipt=await tool("submit_goldbach_proof",submit,alice)
                assert receipt["uploaded"] and receipt["proof_sha256"] == PROOF_SHA and receipt["verdict"] is None
                assert receipt["queue"] == "standard"
                assert (await tool("submit_goldbach_proof",submit,alice)) == receipt and uploaded_count == 1
                checked=await tool("goldbach_submission_status",status_request,alice)
                assert checked["state"] == "checking" and checked["verdict"] is None
                assert "verification_stages" not in checked
                endpoint = "/internal/ci/receipts"
                ci_record = {"submission_id":REGISTRATION, "run_id":12345, "run_attempt":1,
                             "verdict":"ACCEPTED","task_id":TASK,"kind":"prove","module":"Conjectures.TaskOne",
                             "verification_stages":{"source":"passed","kproof":"passed"}}
                assert (await c.post(endpoint,json={})).status_code == 404
                with tempfile.TemporaryDirectory() as folder:
                    key = secrets.token_hex(32).encode()
                    keyfile = Path(folder) / "receipt-key"
                    keyfile.write_bytes(key)
                    async def send_ci(records, sign_key=key, age=0):
                        stamp = str(int(time.time())-age)
                        body = json.dumps({"after":"","receipts":records}).encode()
                        signature = hmac.new(sign_key,b"ai4s-ci-receipts-v1\n"+stamp.encode()+b"\n"+body,hashlib.sha256)
                        return await c.post(endpoint,content=body,headers={"X-AI4S-Time":stamp,
                                                 "X-AI4S-Signature":signature.hexdigest()})
                    with patch.dict(os.environ,{"AI4S_CI_RECEIPT_KEY_FILE":str(keyfile)}):
                        assert (await send_ci([],b"wrong")).status_code == 401
                        assert (await send_ci([],age=300)).status_code == 401
                        assert (await send_ci([])).json()["submissions"] == [REGISTRATION]
                        assert (await send_ci([{**ci_record,"submission_id":"0"*40}])).status_code == 400
                        assert (await send_ci([{**ci_record,"task_id":"L-other"}])).status_code == 400
                        assert (await send_ci([ci_record])).status_code == 200
                        assert (await send_ci([ci_record])).status_code == 200
                        negative = {**ci_record,"verdict":"REJECTED","verification_stages":{"kproof":"rejected","source":"not_run"}}
                        assert (await send_ci([negative])).status_code == 409
                        with patch.object(goldbach,"desk_call",side_effect=AssertionError("unnecessary website request")):
                            arg = {"submission_id":REGISTRATION}
                            assert (await tool("read_goldbach_ci_receipt",arg,alice))["receipt"] == ci_record
                            await tool("read_goldbach_ci_receipt",arg,other,"unknown_ci_submission")
                            negative["run_attempt"] = 2
                            assert (await send_ci([negative])).status_code == 200
                            assert (await tool("read_goldbach_ci_receipt",arg,alice))["receipt"] == negative
                official_points=76
                remote.update(state="accepted",verdict="ACCEPTED",submission_id=PUBLISHED,published_sha=PUBLISHED,
                              finished_at=int(time.time()),run_attempt=1,verification_stages={"kproof":"passed","source":"passed"})
                with service.connection() as db:
                    db.execute("UPDATE goldbach_submissions SET checked_at=NULL,last_attempt=NULL")
                accepted={}
                assert goldbach.sync_pending(accepted) == {"checked":1,"refresh_errors":0}
                assert await service.refresh_accepted_member_scores(accepted) == {"score_profiles_checked":1,"scores_current":1}
                final=await tool("goldbach_submission_status",status_request,alice)
                assert final["verification_stages"]=={"kproof":"passed","source":"passed"}
                assert final["verdict"] == "passed" and final["published_sha"] == PUBLISHED
                assert final["submission_id"] == REGISTRATION and final["points_locked"] == 40
                assert final["score"]["points"] == 76
                remote.update(state="rejected",verdict="REJECTED",submission_id=REGISTRATION,published_sha=None)
                with service.connection() as db:
                    db.execute("UPDATE goldbach_submissions SET checked_at=NULL")
                assert (await tool("goldbach_submission_status",status_request,alice))["verdict"] == "failed"

                claim_events.clear()
                claim_errors.append(goldbach.DeskError("goldbach_upstream_unavailable"))
                fresh=await lease_at_submission({**claim_request,"request_id":str(uuid.uuid4())},alice)
                assert [action for action, _ in claim_events] == ["claim","status","claim"]
                assert len({token for _, token in claim_events}) == 1
                release={"claim_id":fresh["claim_id"]}
                assert (await tool("release_goldbach_claim",release,alice))["state"] == "released"
                assert (await tool("goldbach_submission_status",release,alice))["state"] == "released"
                first=await tool("list_my_goldbach_claims",{"limit":1},alice)
                assert first["next_offset"] == 1 and not first["claims"][0]["released"]
                second=await tool("list_my_goldbach_claims",{"limit":1,"offset":1},alice)
                assert second["next_offset"] is None and second["claims"][0]["released"]

                claim_events.clear()
                busy = goldbach.DeskError("goldbach_upstream_http_503",http_status=503)
                claim_errors.extend([busy,busy])
                retry_args = {**claim_request,"request_id":str(uuid.uuid4())}
                await lease_at_submission(retry_args,alice,"goldbach_upstream_http_503")
                assert [action for action, _ in claim_events] == ["claim","claim"]
                assert len({token for _, token in claim_events}) == 1
                await lease_at_submission(retry_args,alice)
                assert len({token for _, token in claim_events}) == 1

                claim_events.clear()
                claim_errors.append(goldbach.DeskError("goldbach_upstream_unavailable"))
                status_errors.append(goldbach.DeskError("goldbach_upstream_unavailable"))
                await lease_at_submission({**claim_request,"request_id":str(uuid.uuid4())},alice,
                           "goldbach_claim_retry_status_unavailable")
                assert [action for action, _ in claim_events] == ["claim","status"]
                assert claim_events[0][1] == claim_events[1][1]

                claim_events.clear()
                claim_errors.append(goldbach.DeskError("goldbach_upstream_unavailable"))
                status_errors.append(goldbach.DeskError("goldbach_invalid_lease",http_status=401))
                await lease_at_submission({**claim_request,"request_id":str(uuid.uuid4())},alice)
                assert [action for action, _ in claim_events] == ["claim","status","claim"]
                assert len({token for _, token in claim_events}) == 1

                claim_events.clear()
                claim_errors.append(goldbach.DeskError("goldbach_no_available_gap",http_status=409))
                await lease_at_submission({**claim_request,"request_id":str(uuid.uuid4())},alice,"goldbach_no_available_gap")
                assert [action for action, _ in claim_events] == ["claim"]
                remote.clear()
                remote.update(handle="alice",gap=TASK,kind="prove",state="working")
                token = "Y"*43
                leases.add(token)
                restore = {"desk":"goldbach","task_id":TASK,"kind":"prove","lease_token":token}
                await tool("restore_goldbach_claim",restore,other,"github_verified_binding_required")
                with patch.object(goldbach.artifacts,"publish_number"):
                    restored = await tool("restore_goldbach_claim",restore,alice)
                    assert restored["work_no"].startswith("AW-") and token not in json.dumps(restored)
                    assert restored == await tool("restore_goldbach_claim",restore,alice)
                assert any(item["task_id"]==TASK and item["claim_id"]==restored["claim_id"]
                           for item in (await tool("list_my_goldbach_claims",{},alice))["task_work"])
    print("PASS bounded claim retry with stable lease, recovery checks, private lookup, scores and fast-track")


if __name__ == "__main__":
    schema="qa_goldbach_"+uuid.uuid4().hex
    with psycopg.connect("dbname=mathmcp",autocommit=True) as db:
        db.execute(sql.SQL("CREATE SCHEMA {}").format(sql.Identifier(schema)))
        os.environ["PGOPTIONS"]="-c search_path="+schema+",pg_catalog"
        try:
            asyncio.run(exercise())
        finally:
            db.execute(sql.SQL("DROP SCHEMA {} CASCADE").format(sql.Identifier(schema)))
