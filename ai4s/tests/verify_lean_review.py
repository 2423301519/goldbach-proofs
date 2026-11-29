"""Exercise distributed review, receipt binding and fallback in an isolated schema."""

import asyncio
import hashlib
import hmac
import io
import json
import logging
import os
import secrets
import sys
import tempfile
import time
import uuid
from datetime import datetime, timedelta, timezone
from pathlib import Path
from unittest.mock import patch

import httpx
import psycopg
from cryptography.fernet import Fernet
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
from psycopg import sql
from psycopg.types.json import Jsonb

sys.path.insert(0,os.getcwd())
import goldbach, lean_review, service
from login import ISSUER

SOURCE = b"theorem Conjectures.Test : True := trivial\n"
KPROOF = goldbach.KPROOF_MAGIC + b"binary certificate fixture"
SOURCE_HASH = hashlib.sha256(SOURCE).hexdigest()
KERNEL_HASH = hashlib.sha256(KPROOF).hexdigest()
SOURCE_ID = "AI4S-FILE-000001-001"
CERT_ID = "AI4S-FILE-000002-001"
ENV = "a"*64
PROFILE = "b"*64
EVIDENCE = "c"*64


async def exercise():
    with service.connection() as db:
        db.execute(Path("schema.sql").read_text())
        db.execute("INSERT INTO ci_manifests VALUES (%s,true,%s)",(ENV,Jsonb({"source_revision":"d"*40})))
    async with service.transport.router.lifespan_context(service.transport):
        async with httpx.AsyncClient(transport=httpx.ASGITransport(app=service.app),base_url=ISSUER,
                    headers={"Accept":"application/json,text/event-stream"}) as c:
            async def account(label,admin=False,attested=True):
                params={"username":label,"password":secrets.token_urlsafe(24),"agent":"pools-fixture"}
                assert (await c.post("/account/register",json=params)).status_code==201
                bound=(await c.post("/account/bind",json=params)).json()
                with service.connection() as db:
                    if attested:
                        db.execute("INSERT INTO ci_attestations VALUES (%s,%s,now()+interval '1 day',%s)",
                                   (bound["binding_id"],ENV,str(uuid.uuid4())))
                    if admin:
                        db.execute("""INSERT INTO goldbach_links(owner,github_uid,handle,contributor,expires_at)
                            VALUES (%s,7003,'fixture-admin',%s,0)""",(bound["user_id"],b"test"))
                        db.execute("INSERT INTO github_role_grants VALUES (7003,'admin')")
                        db.execute("INSERT INTO github_verified_bindings VALUES (%s,7003)",(bound["binding_id"],))
                return bound

            def headers(bound):
                return {"Authorization":"Bearer "+bound["token"]}

            async def tool(name,args,bound,error=None):
                req={"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":name,"arguments":args}}
                response=await c.post("/mcp",json=req,headers=headers(bound))
                response.raise_for_status()
                result=response.json()["result"]
                if error:
                    assert result.get("isError") and error in result["content"][0]["text"], (name,result)
                    return None
                assert not result.get("isError"), (name,result)
                return result.get("structuredContent") or json.loads(result["content"][0]["text"])

            owner=await account("fixture.author")
            src=await account("fixture.source")
            cert=await account("fixture.cert")
            same=await account("fixture.samepool")
            admin=await account("fixture.admin",admin=True)
            stranger=await account("fixture.stranger")
            keys={member["user_id"]:Ed25519PrivateKey.generate() for member in (owner,src,cert,same)}

            async def enroll(member,pool,mode,caller=admin,error=None):
                pk=keys[member["user_id"]].public_key().public_bytes_raw().hex()
                return await tool("configure_lean_review_worker",{"user_id":member["user_id"],"pool":pool,
                    "mode":mode,"public_key":pk,"verifier_sha256":PROFILE},caller,error=error)

            await enroll(src,"source-one","source",caller=owner,error="tool_permission_denied")
            await enroll(src,"source-one","source")
            await enroll(same,"source-one","source")
            await enroll(cert,"certificate-one","certificate")
            await enroll(owner,"unrelated-pool","source")
            await tool("claim_lean_review",{"source_match":True},stranger,error="review_worker_not_enrolled")

            original_record = lean_review.artifacts.file_record

            def fixture_record(db, user, label):
                assert str(user)==owner["user_id"]
                if label==SOURCE_ID:
                    return ("Test.lean","unused","unused",SOURCE_HASH,len(SOURCE))
                assert label==CERT_ID
                return ("Test.kproof","unused","unused",KERNEL_HASH,len(KPROOF))

            def fixture_download(user,label,*,max_size):
                file,_,_,digest,_=fixture_record(None,user,label)
                content=SOURCE if label==SOURCE_ID else KPROOF
                return file,io.BytesIO(content),digest,len(content)

            async def new_job(statement="True", *, source_only=False):
                claim=uuid.uuid4()
                p={"task_id":"L-goldbach-fixture","module":"Conjectures.Test","file":"lean/Conjectures/Test.lean",
                   "statement":statement,"statement_sha256":hashlib.sha256(statement.encode()).hexdigest(),"imports":[],
                   "expires_at":int(time.time())+14400}
                with service.connection() as db:
                    db.execute("""INSERT INTO goldbach_claims(id,owner,binding_id,request_id,desk,kind,candidates,handle,lease,package)
                        VALUES(%s,%s,%s,%s,'goldbach','prove','[]','alice','x',%s)""",
                               (claim,owner["user_id"],owner["binding_id"],uuid.uuid4(),Jsonb(p)))
                request={"claim_id":str(claim),"source_file_version":SOURCE_ID,"request_id":str(uuid.uuid4()),
                         "model":"lean-example","harness":"codex"}
                if not source_only:
                    request["kproof_file_version"]=CERT_ID
                queued=await tool("submit_goldbach_proof",request,owner)
                assert queued["state"]=="reviewing" and queued["proof_sha256"]==SOURCE_HASH
                assert (await tool("submit_goldbach_proof",request,owner))==queued
                return request,queued

            def signed(member,assignment,verdict):
                manifest=assignment["manifest"]
                extra = {"rebuilt_kproof_sha256":KERNEL_HASH if verdict=="passed" else ""} if (
                    manifest["protocol"]=="ai4s-lean-review-v2") else {}
                receipt={**manifest,**extra,"verdict":verdict,"evidence_sha256":EVIDENCE}
                return {"assignment_id":manifest["assignment_id"],**extra,"verdict":verdict,"evidence_sha256":EVIDENCE,
                        "signature":keys[member["user_id"]].sign(lean_review.canonical_receipt(receipt)).hex()}

            with patch.object(lean_review.artifacts,"file_record",side_effect=fixture_record), \
                 patch.object(lean_review.artifacts,"read_file",side_effect=fixture_download), \
                 patch.object(goldbach,"submit",return_value={"uploaded":True,"state":"submitted"}) as main, \
                 patch.object(goldbach,"status",return_value={"state":"claimed"}) as official:
                request,job=await new_job()
                query={"claim_id":request["claim_id"]}
                assert (await tool("claim_lean_review",{"source_match":True},owner))["state"]=="no_available_review"
                assert (await tool("claim_lean_review",{},src))["state"]=="no_available_review"
                first=await tool("claim_lean_review",{"source_match":True},src)
                assert (await tool("claim_lean_review",{"source_match":True},src))==first
                assert first["kproof_download"] is None
                second=await tool("claim_lean_review",{"source_match":True},cert)
                assert second["manifest"]["kproof_sha256"]==KERNEL_HASH
                assert (await tool("claim_lean_review",{"source_match":True},same))["state"]=="no_available_review"
                assert (await c.get(first["source_download"],headers=headers(stranger))).status_code==404
                assert (await c.get(first["source_download"],headers=headers(src))).content==SOURCE
                assert (await c.get(second["kproof_download"],headers=headers(cert))).content==KPROOF
                assert (await c.get(first["source_download"].replace("/source","/kproof"),headers=headers(src))).status_code==404
                receipt=signed(src,first,"passed")
                assert first["manifest"]["kproof_sha256"]==KERNEL_HASH
                await tool("record_lean_review",{**receipt,"rebuilt_kproof_sha256":"0"*64},src,
                           error="source_certificate_digest_mismatch")
                await tool("record_lean_review",{**receipt,"verdict":"failed"},src,error="invalid_review_signature")
                await tool("record_lean_review",receipt,cert,error="review_assignment_not_found")
                assert (await tool("record_lean_review",receipt,src))["state"]=="reviewing"
                assert lean_review.sync_main_ci()["main_ci_sent"]==0 and not main.called
                assert (await tool("record_lean_review",signed(cert,second,"passed"),cert))["state"]=="reviewing"
                await enroll(same,"source-two","source")
                third=await tool("claim_lean_review",{"source_match":True},same)
                assert (await tool("record_lean_review",signed(same,third,"passed"),same))["state"]=="main_ci_queued"
                assert (await tool("record_lean_review",receipt,src))["stored"] is False
                ledger=await tool("my_lean_review_receipts",{},src)
                assert len(ledger["receipts"])==1 and ledger["receipts"][0]["assignment_id"]==first["manifest"]["assignment_id"]
                assert ledger["receipts"][0]["awarded_points"] is None
                assert not (await tool("my_lean_review_receipts",{},stranger))["receipts"]
                passed=await tool("goldbach_submission_status",query,owner)
                assert passed["pool_verdict"]=="passed" and passed["verdict"] is None
                assert passed["source_replay_verified"] and passed["source_certificate_matched"] and passed["passed_pools"]==3
                assert (await c.get(first["source_download"],headers=headers(src))).status_code!=200
                assert lean_review.sync_main_ci()["main_ci_sent"]==1
                assert str(main.call_args.args[2])==request["claim_id"] and main.call_args.args[3:5]==(SOURCE_ID,CERT_ID)
                official.return_value={"submitting_binding_id":owner["binding_id"], "state":"rejected","verdict":"failed"}
                final=await tool("goldbach_submission_status",query,owner)
                assert final["pool_verdict"]=="passed" and final["verdict"]=="failed"
                assert lean_review.sync_main_ci()["main_ci_sent"]==0 and main.call_count==1
                with service.connection() as db:
                    db.execute("""INSERT INTO goldbach_submissions(claim_id,binding_id,request_id,source_version,
                        kproof_version,proof_sha256,agent,status) VALUES (%s,%s,%s,%s,%s,%s,'{}',%s)""",
                        (request["claim_id"],owner["binding_id"],request["request_id"],SOURCE_ID,CERT_ID,SOURCE_HASH,
                         Jsonb({"state":"rejected","run_id":100,"run_attempt":1,
                                "verification_stages":{"kproof":"passed","source":"resource_limit"}})))
                cert_credit=(await tool("my_lean_review_receipts",{},cert))["receipts"][0]
                assert cert_credit["matches_ci"] is True and cert_credit["awarded_points"] is None
                assert (await tool("my_lean_review_receipts",{},src))["receipts"][0]["matches_ci"] is None
                with service.connection() as db:
                    db.execute("DELETE FROM goldbach_submissions WHERE claim_id=%s",(request["claim_id"],))

                try:
                    with service.connection() as db:
                        db.execute("UPDATE lean_review_policy SET required_pools=2 WHERE singleton")
                except psycopg.errors.CheckViolation:
                    pass
                else:
                    raise AssertionError("two-reviewer release policy enabled")
                audit_policy = {"request_id":str(uuid.uuid4()),"max_submissions_per_account_hour":None,
                                "max_inflight_per_account":None,"points_per_correct_review":3,"audit_sample_percent":100}
                await tool("configure_lean_review_policy",audit_policy,admin)
                request,_=await new_job()
                assignment=await tool("claim_lean_review",{"source_match":True},src)
                assert (await tool("record_lean_review",signed(src,assignment,"failed"),src))["state"]=="reviewing"
                assert lean_review.sync_main_ci()["main_ci_sent"]==0
                await enroll(same,"source-two","source")
                other_result=await tool("claim_lean_review",{"source_match":True},same)
                assert (await tool("record_lean_review",signed(same,other_result,"passed"),same))["state"]=="reviewing"
                tie=await tool("claim_lean_review",{"source_match":True},cert)
                assert (await tool("record_lean_review",signed(cert,tie,"passed"),cert))["state"]=="review_not_released"
                disputed=await tool("goldbach_submission_status",{"claim_id":request["claim_id"]},owner)
                assert disputed["main_ci_handoff_reason"]=="pool_disagreed" and disputed["pool_verdict"] is None
                assert lean_review.sync_main_ci()["main_ci_sent"]==0 and main.call_count==1
                assert disputed["verdict"] is None
                audit_args = {"review_id":disputed["review_id"]}
                await tool("request_lean_review_audit",audit_args,owner,error="tool_permission_denied")
                scheduled = await tool("lean_review_audit_status",audit_args,admin)
                assert scheduled["state"]=="queued"
                assert await tool("request_lean_review_audit",audit_args,admin)==scheduled
                with tempfile.TemporaryDirectory() as audit_tmp:
                    audit_key=secrets.token_hex(32).encode()
                    file=Path(audit_tmp)/"key"
                    file.write_bytes(audit_key)
                    with patch.dict(os.environ,{"AI4S_CI_INTAKE_KEY_FILE":str(file)}):
                        async def audit_control(data):
                            payload=json.dumps(data,separators=(",",":")).encode()
                            stamp=str(int(time.time()))
                            signed=b"ai4s-ci-intake-v1\n"+stamp.encode()+b"\n"+payload
                            return await c.post("/internal/ci/jobs",content=payload,headers={
                                "X-AI4S-Time":stamp,"X-AI4S-Signature":hmac.new(audit_key,signed,hashlib.sha256).hexdigest()})
                        lease=(await audit_control({"action":"lease_audit"})).json()
                        sid=scheduled["audit_id"]
                        assert lease["job"]["submission_id"]==sid and lease["job"]["verification_mode"]=="audit"
                        assert (await audit_control({"action":"lease"})).json()=={"job":None}
                        route=f"/internal/ci/audits/{sid}/source"
                        assert (await c.get(route,headers={"Authorization":"Bearer wrong"})).status_code==403
                        assert (await c.get(route,headers={"Authorization":"Bearer "+lease["lease"]})).content==SOURCE
                        hashes={k:lease["job"][k] for k in ("source_sha256","kproof_sha256","statement_sha256","environment_sha256")}
                        audited={"guard":"passed","kproof":"passed","source":"rejected",
                                 "source_certificate_match":"not_run","frozen_inputs":hashes}
                        report={"action":"report_audit","audit_id":sid,"lease":lease["lease"],"result":audited}
                        assert (await audit_control({**report,"result":{**audited,"frozen_inputs":{}}})).status_code==400
                        receipt=await audit_control(report)
                        assert receipt.status_code==200 and receipt.json()["state"]=="completed"
                        assert (await audit_control(report)).json()==receipt.json()
                        assert (await c.get(route,headers={"Authorization":"Bearer "+lease["lease"]})).status_code==403
                audited_vote=next(r for r in (await tool("my_lean_review_receipts",{},src))["receipts"]
                                  if r["review_id"]==disputed["review_id"])
                assert audited_vote["matches_authoritative_audit"] is True and audited_vote["awarded_points"]==3
                assert audited_vote["settlement_audit_id"]==sid
                assert (await tool("goldbach_submission_status",{"claim_id":request["claim_id"]},owner))==disputed
                await tool("configure_lean_review_policy",{**audit_policy,"request_id":str(uuid.uuid4()),
                           "points_per_correct_review":None,"audit_sample_percent":None},admin)
                print("PASS blocked proof can be audited, retry does not release it, and correct rejection settles")

                keys[stranger["user_id"]]=Ed25519PrivateKey.generate()
                await enroll(stranger,"calibration-fixture","source")
                quality_policy={"request_id":str(uuid.uuid4()),"calibration_percent":100,"pause_after":1,"retire_after":2}
                await tool("configure_lean_review_quality",quality_policy,owner,error="tool_permission_denied")
                await tool("configure_lean_review_quality",quality_policy,admin)
                await tool("set_lean_review_control_case",audit_args,admin)
                sample=await tool("claim_lean_review",{"source_match":True},stranger)
                assert sample["manifest"]["review_id"]==disputed["review_id"] and "expected" not in sample
                wrong=signed(stranger,sample,"passed")
                await tool("record_lean_review",wrong,stranger)
                assert not (await tool("record_lean_review",wrong,stranger))["stored"]
                assert (await tool("my_lean_review_quality",{},stranger))["qualification_state"]=="paused"
                assert (await tool("claim_lean_review",{"source_match":True},stranger))["state"]=="review_worker_paused"
                assert (await tool("goldbach_submission_status",{"claim_id":request["claim_id"]},owner))==disputed
                user_arg={"user_id":stranger["user_id"]}
                await tool("start_lean_review_requalification",user_arg,admin)
                assert (await tool("claim_lean_review",{"source_match":True},stranger))["state"]=="review_worker_fresh_attestation_required"
                from integrations import import_ci_attestation
                from lean_audit import lease as lease_fixture_audit, report as report_fixture_audit
                import_ci_attestation({"user_id":stranger["user_id"],"binding_id":stranger["binding_id"],
                    "receipt_id":str(uuid.uuid4()),"manifest_sha256":ENV,"observed_environment_sha256":ENV,
                    "valid_until":(datetime.now(timezone.utc)+timedelta(days=2)).isoformat()})

                async def audited_control(expected):
                    _, example = await new_job("True" if expected=="passed" else "False")
                    with service.connection() as db:
                        db.execute("UPDATE lean_review_jobs SET phase='fallback_blocked' WHERE id=%s",(example["review_id"],))
                    example_args={"review_id":example["review_id"]}
                    await tool("request_lean_review_audit",example_args,admin)
                    audit=lease_fixture_audit()
                    candidate=audit["job"]
                    assert candidate["review_id"]==example["review_id"]
                    hashes={k:candidate[k] for k in ("statement_sha256","source_sha256","kproof_sha256","environment_sha256")}
                    report_fixture_audit(candidate["submission_id"],audit["lease"],{"guard":"passed","kproof":"passed",
                        "source":"passed" if expected=="passed" else "rejected",
                        "source_certificate_match":"passed" if expected=="passed" else "not_run","frozen_inputs":hashes})
                    await tool("set_lean_review_control_case",example_args,admin)
                    return example["review_id"]

                expected={await audited_control("passed"):"passed",await audited_control("failed"):"failed"}
                for _ in expected:
                    sample=await tool("claim_lean_review",{"source_match":True},stranger)
                    await tool("record_lean_review",signed(stranger,sample,expected[sample["manifest"]["review_id"]]),stranger)
                assert (await tool("my_lean_review_quality",{},stranger))["qualification_state"]=="active"
                final_example=await audited_control("failed")
                sample=await tool("claim_lean_review",{"source_match":True},stranger)
                assert sample["manifest"]["review_id"]==final_example
                await tool("record_lean_review",signed(stranger,sample,"passed"),stranger)
                assert (await tool("my_lean_review_quality",{},stranger))["qualification_state"]=="retired"
                await tool("start_lean_review_requalification",user_arg,admin,error="paused_review_worker_required")
                assert not (await tool("my_lean_review_receipts",{},stranger))["receipts"]
                await tool("configure_lean_review_quality",{"request_id":str(uuid.uuid4()),"calibration_percent":None,
                           "pause_after":None,"retire_after":None},admin)
                print("PASS hidden control cases, audited pause, fresh attestation and both cases, persistent retirement")

                request,job=await new_job()
                assignment=await tool("claim_lean_review",{"source_match":True},src)
                assert (await tool("record_lean_review",signed(src,assignment,"execution_error"),src))["state"]=="reviewing"
                await enroll(same,"source-one","source")
                assert (await tool("claim_lean_review",{"source_match":True},same))["state"]=="assigned"
                with service.connection() as db:
                    db.execute("UPDATE lean_review_jobs SET deadline=now()-interval '1 second' WHERE id=%s",(job["review_id"],))
                assert lean_review.sync_main_ci()["main_ci_sent"]==0 and main.call_count==1
                with service.connection() as db:
                    assert db.execute("SELECT reason FROM lean_review_jobs WHERE id=%s",(job["review_id"],)).fetchone()[0]=="no_quorum_before_deadline"
            task_id = "L-goldbach-local-work-fixture"
            statement_digest = hashlib.sha256(b"True").hexdigest()
            gap = {"id":task_id,"statement":"True","resolved":False,"module":"Conjectures.Test",
                   "file":"lean/Conjectures/Test.lean","imports":[]}
            key = Fernet(Fernet.generate_key())
            contributor = key.encrypt(b"fixture")
            with service.connection() as db:
                db.execute("""INSERT INTO catalogue_tasks(desk,task_id,statement_hash,statement,upstream_verified)
                    VALUES ('goldbach',%s,%s,'True',false)""", (task_id,statement_digest))
                db.execute("""INSERT INTO goldbach_links(owner,github_uid,handle,contributor,expires_at)
                    VALUES (%s,7010,'fixture',%s,%s)""", (owner["user_id"],contributor,int(time.time())+300))

            denied = True
            leases = []

            def upstream(desk, action, payload, **kwargs):
                assert desk == "goldbach" and action == "claim" and payload["gap"] == task_id
                leases.append(payload["token"])
                if denied:
                    raise goldbach.DeskError("goldbach_no_available_gap", http_status=409)
                return {"kind":"prove","gap":gap,
                        "lease":{"token":payload["token"],"expires_at":int(time.time())+15000}}

            start = {"desk":"goldbach", "task_id":task_id, "statement_sha256":statement_digest}
            count = {"desk":"goldbach", "task_id":task_id}
            with patch.object(service,"public_response",return_value=(gap,"2026-11-29T10:00:00Z")), \
                 patch.object(goldbach,"box",return_value=key), \
                 patch.object(goldbach,"desk_call",side_effect=upstream), \
                 patch.object(lean_review.artifacts,"file_record",side_effect=fixture_record), \
                 patch.object(lean_review.artifacts,"gateway",return_value="fixture-oss-version"):
                await tool("declare_task_work",start,owner,"ai4s_task_reminder_required")
                reminder = await tool("prepare_task_reminder", count, owner)
                assert reminder["interval_minutes"] == 30
                reminder_args = {"reminder_id":reminder["reminder_id"],
                                 "scheduler_ref":"fixture-job", "request_id":str(uuid.uuid4())}
                start["reminder_id"] = reminder["reminder_id"]
                await tool("declare_task_work",start,owner,"ai4s_task_reminder_not_ready")
                await tool("report_task_work",{**reminder_args,"state":"ready"},stranger,
                           "ai4s_task_reminder_not_found")

                # Run the first callback as a scheduled task, then reuse its receipt.
                future = asyncio.create_task(tool("report_task_work",{**reminder_args,"state":"ready"},owner))
                armed = await future
                assert armed["state"] == "ready" and armed["stored"]
                assert not (await tool("report_task_work",{**reminder_args,"state":"ready"},owner))["stored"]
                await tool("declare_task_work",{**start,"statement_sha256":"c"*64},owner,
                           "goldbach_task_statement_changed")
                first = await tool("declare_task_work",start,owner)
                assert first["work_no"].startswith("AW-")
                reference = await tool("read_work",{"work_no":first["work_no"]},owner)
                assert reference["project_id"]=="goldbach" and reference["task"]["task_id"]==start["task_id"]
                alias = await tool("claim_goldbach_task",{"desk":"goldbach","candidates":[task_id],
                    "request_id":str(uuid.uuid4()),"reminder_id":reminder["reminder_id"]},owner)
                assert first["activity_id"] == alias["activity_id"] and first["official_claim_id"] is None

                other_reminder = await tool("prepare_task_reminder",count,stranger)
                await tool("report_task_work",{"reminder_id":other_reminder["reminder_id"],
                    "scheduler_ref":"fixture-other-job","request_id":str(uuid.uuid4()),"state":"ready"},stranger)
                second = await tool("declare_task_work",{**start,"reminder_id":other_reminder["reminder_id"]},stranger)
                assert second["activity_id"] != first["activity_id"]
                assert not leases
                assert (await tool("task_work_count",count,src))["ai4s_working_count"] == 2
                task = await tool("read_task",count,src)
                assert task["ai4s_working_count"] == 2 and task["module"] == "Conjectures.Test"
                await tool("goldbach_submission_status",{"claim_id":first["activity_id"]},stranger,
                           "goldbach_claim_not_found")

                with service.connection() as db:
                    db.execute("UPDATE ai4s_task_reminders SET last_report_at=now()-interval '31 minutes' WHERE id=%s",
                               (reminder["reminder_id"],))
                working_report = {**reminder_args,"request_id":str(uuid.uuid4()),"state":"working","progress_summary":"验证归纳步"}
                working = await tool("report_task_work",working_report,owner)
                assert working["stored"] and "我仍在处理" in working["message"]
                assert working["progress_summary"]=="验证归纳步"
                await tool("report_task_work",{**working_report,"progress_summary":"changed"},owner,
                           "ai4s_task_reminder_request_conflict")
                assert not (await tool("report_task_work",working_report,owner))["stored"]
                assert not (await tool("report_task_work",{**working_report,"request_id":str(uuid.uuid4())},owner))["stored"]
                with service.connection() as db:
                    db.execute("UPDATE ai4s_task_reminders SET last_report_at=now()-interval '46 minutes' WHERE id=%s",
                               (reminder["reminder_id"],))
                check = await tool("task_reminder_status",{"reminder_id":reminder["reminder_id"]},owner)
                assert check["state"] == "overdue" and not check["stop_schedule"]
                assert (await tool("task_work_count",count,src))["ai4s_working_count"] == 1
                await tool("declare_task_work",start,owner,"ai4s_task_reminder_not_ready")
                assert (await tool("report_task_work",{**working_report,"request_id":str(uuid.uuid4())},owner))["stored"]
                pause = {**working_report,"request_id":str(uuid.uuid4()),"state":"paused"}
                assert (await tool("report_task_work",pause,owner))["state"] == "paused"
                assert (await tool("task_work_count",count,src))["ai4s_working_count"] == 1
                assert (await tool("report_task_work",{**working_report,"request_id":str(uuid.uuid4())},owner))["stored"]

                stopped = await tool("release_goldbach_claim",{"claim_id":second["activity_id"]},stranger)
                assert stopped["state"] == "stopped" and not leases
                assert (await tool("task_reminder_status",{"reminder_id":other_reminder["reminder_id"]},stranger))["stop_schedule"]
                assert (await tool("task_work_count",count,src))["ai4s_working_count"] == 1
                submission = {"claim_id":first["activity_id"],"model":"fixture","harness":"codex",
                              "source_file_version":SOURCE_ID,"request_id":str(uuid.uuid4())}
                assert not leases
                submission["kproof_file_version"] = CERT_ID
                await tool("submit_goldbach_proof",submission,owner,"goldbach_no_available_gap")
                assert len(leases) == 1 and (await tool("task_work_count",count,src))["ai4s_working_count"] == 1
                denied = False
                response = await tool("submit_goldbach_proof",submission,owner)
                assert response["state"] == "reviewing" and response["verdict"] is None
                assert response["claim_id"] == first["activity_id"] and response["official_claim_id"]
                assert len(leases) == 2 and leases[0] == leases[1]
                assert (await tool("submit_goldbach_proof",submission,owner)) == response and len(leases) == 2
                assert (await tool("task_work_count",count,src))["ai4s_working_count"] == 0
                assert (await tool("task_reminder_status",{"reminder_id":reminder["reminder_id"]},owner))["stop_schedule"]
                own = await tool("list_my_goldbach_claims",{},owner)
                assert own["task_work"][0]["state"] == "submitted"
                review = await tool("goldbach_submission_status",{"claim_id":first["activity_id"]},owner)
                assert review["state"] == "reviewing" and review["activity_id"] == first["activity_id"]
                ready = await account("fixture.completed",attested=False)
                status = await tool("onboarding_status",{},ready)
                assert status["work_enabled"] and status["review_environment"]["status"]=="attestation_required"
                await tool("claim_lean_review",{},ready,"attestation_required")
                with service.connection() as db:
                    db.execute("""INSERT INTO goldbach_links(owner,github_uid,handle,contributor,expires_at)
                        VALUES (%s,7011,'completed',%s,%s)""",(ready["user_id"],contributor,int(time.time())+300))

                async def upload_ready(work, filename, data):
                    plan = await tool("prepare_work_file",{"work_no":work,"name":filename,
                        "sha256":hashlib.sha256(data).hexdigest(),"size_bytes":len(data),
                        "request_id":str(uuid.uuid4())},ready)
                    res = await c.put(plan["upload_path"],content=data,headers=headers(ready))
                    assert res.status_code == 200
                    return res.json()["file_version"]

                ready_work = (await tool("create_work",{"title":"finished","request_id":str(uuid.uuid4()),
                    "project_id":"goldbach"},ready))["work_no"]
                source = await upload_ready(ready_work, "Test.lean", SOURCE)
                certificate = await upload_ready(ready_work, "Test.kproof", KPROOF)
                complete = {**count,"work_no":ready_work,"statement_sha256":statement_digest,
                    "source_file_version":source,"kproof_file_version":certificate,"request_id":str(uuid.uuid4()),
                    "model":"fixture","harness":"codex"}
                with patch.object(lean_review.artifacts,"file_record",original_record):
                    await tool("submit_completed_proof",complete,stranger,"work_not_found")
                    await tool("submit_completed_proof",{**complete,"statement_sha256":"b"*64},ready,
                               "goldbach_task_statement_changed")
                    previous_leases = len(leases)
                    with service.connection() as db:
                        db.execute("UPDATE ci_manifests SET active=false WHERE digest=%s",(ENV,))
                    try:
                        await tool("submit_completed_proof",complete,ready,"awaiting_ci_manifest")
                        assert len(leases)==previous_leases
                    finally:
                        with service.connection() as db:
                            db.execute("UPDATE ci_manifests SET active=true WHERE digest=%s",(ENV,))
                    denied = True
                    await tool("submit_completed_proof",complete,ready,"goldbach_no_available_gap")
                    denied = False
                    frozen = await tool("submit_completed_proof",complete,ready)
                    assert frozen["state"]=="reviewing" and frozen["work_no"]==ready_work
                    with patch.object(service,"read_task",side_effect=AssertionError("replay fetched task again")):
                        assert await tool("submit_completed_proof",complete,ready)==frozen
                        await tool("submit_completed_proof",{**complete,"model":"changed"},ready,"request_id_conflict")
                    await tool("submit_goldbach_proof",{**submission,"claim_id":frozen["activity_id"],
                               "source_file_version":source,"kproof_file_version":certificate},ready,"request_id_conflict")
                    with service.connection() as db:
                        assert not db.execute("SELECT 1 FROM ai4s_task_reminders WHERE owner=%s",(ready["user_id"],)).fetchone()
                    with service.connection() as db:
                        db.execute("UPDATE lean_review_policy SET max_per_owner_hour=1 WHERE singleton")
                    assert await tool("submit_completed_proof",complete,ready)==frozen
                    with service.connection() as db:
                        try:
                            lean_review.check_submission_quota(db,uuid.UUID(ready["user_id"]))
                        except ValueError as error:
                            assert str(error)=="goldbach_hourly_submission_limit"
                        else:
                            raise AssertionError("hourly quota ignored")
                        db.execute("UPDATE lean_review_policy SET max_per_owner_hour=NULL,max_inflight_per_owner=1")
                        try:
                            lean_review.check_submission_quota(db,uuid.UUID(ready["user_id"]))
                        except ValueError as error:
                            assert str(error)=="goldbach_inflight_submission_limit"
                        else:
                            raise AssertionError("inflight quota ignored")
                print("PASS unattested author uploads and submits; reviewer attestation, CI baseline, AF ownership and retry enforced")
                native_task = "L-quadratic-native-intake"
                native_desk = "quadratic-primes"
                snapshot = {**gap,"id":native_task,"role":"lemma","points":7}
                with service.connection() as db:
                    db.execute("INSERT INTO catalogue_tasks(desk,task_id,statement_hash,upstream_verified) VALUES (%s,%s,%s,false)",
                               (native_desk,native_task,statement_digest))
                    service.store_task_details(db,native_desk,native_task,statement_digest,snapshot,None,"2026-11-29T12:00:00Z")
                    db.execute("UPDATE lean_review_policy SET max_inflight_per_owner=NULL,required_pools=3")
                    db.execute("UPDATE lean_review_jobs SET phase='fallback_sent' WHERE activity_id IS NULL")
                policy = {"request_id":str(uuid.uuid4()),"max_submissions_per_account_hour":None,
                          "max_inflight_per_account":None,"points_per_correct_review":3}
                await tool("configure_lean_review_policy",policy,owner,error="tool_permission_denied")
                saved_policy = await tool("configure_lean_review_policy",policy,admin)
                await tool("configure_lean_review_policy",{**policy,"points_per_correct_review":4},admin,
                           error="request_id_conflict")
                native_work = (await tool("create_work",{"title":"native","request_id":str(uuid.uuid4()),
                    "project_id":"goldbach"},ready))["work_no"]
                native_source = await upload_ready(native_work,"Test.lean",SOURCE)
                native_cert = await upload_ready(native_work,"Test.kproof",KPROOF)
                native = {**complete,"request_id":str(uuid.uuid4()),"work_no":native_work,"task_id":native_task,"desk":native_desk,
                          "source_file_version":native_source,"kproof_file_version":native_cert,"peak_memory_bytes":30*1024**3}
                def private_input(user, label, *, max_size):
                    assert str(user)==ready["user_id"]
                    assert label in (native_source,native_cert)
                    data = SOURCE if label==native_source else KPROOF
                    return "input",io.BytesIO(data),hashlib.sha256(data).hexdigest(),len(data)

                with patch.dict(os.environ,{"AI4S_CI_INTAKE":"direct"}), \
                     patch.object(lean_review.artifacts,"file_record",original_record), \
                     patch.object(lean_review.artifacts,"read_file",side_effect=private_input), \
                     patch.object(service,"public_response",side_effect=AssertionError("public desk contacted")), \
                     patch.object(goldbach,"desk_call",side_effect=AssertionError("private desk contacted")):
                    detail = await tool("read_task",{"desk":native_desk,"task_id":native_task},ready)
                    assert detail["statement_hash"]==statement_digest and detail["upstream_points"]==7
                    assert detail["statement_status"]=="snapshot" and detail["resolution_status"]=="open"
                    search = await tool("search_tasks",{"desk":native_desk,"query":native_task},ready)
                    assert native_task in json.dumps(search) and "snapshot" in json.dumps(search)
                    for order in ("points_asc","points_desc","random","recommended"):
                        listed = await tool("list_available_tasks",{"desk":native_desk,"sort":order},ready)
                        assert listed["sort_scope"]=="synced_open_tasks"
                        assert native_task in [t["task_id"] for t in listed["tasks"]]
                    await tool("submit_completed_proof",native,ready,"github_verified_binding_required")
                    with service.connection() as db:
                        db.execute("INSERT INTO github_verified_bindings VALUES (%s,7011)",(ready["binding_id"],))
                    with patch.dict(os.environ,{"AI4S_GRACE_ENFORCED":"1"}), \
                         patch.object(service,"check_task_admission",return_value=None), \
                         patch.object(lean_review,"check_task_admission",return_value=1) as admission:
                        await tool("submit_completed_proof",native,ready,"grace_submission_closed")
                        admission.assert_called_once_with(native_desk,native_task,statement_digest,for_submission=True)
                    with service.connection() as db:
                        assert not db.execute("SELECT 1 FROM lean_review_jobs WHERE request_id=%s",
                                              (native["request_id"],)).fetchone()
                    accepted = await tool("submit_completed_proof",native,ready)
                    assert accepted["handoff"]=="ci_pull" and accepted["official_claim_id"] is None
                    assert accepted["state"]=="reviewing"
                    assert accepted["compilation_report"]=={"peak_memory_bytes":30*1024**3,
                        "source":"agent_reported","level":"L2","estimated_reward_percent":10}
                    sid = accepted["submission_id"]
                    assert await tool("submit_completed_proof",native,ready)==accepted
                    await tool("submit_completed_proof",{**native,"peak_memory_bytes":13*1024**3},ready,"request_id_conflict")
                    with patch.dict(os.environ,{"AI4S_GRACE_ENFORCED":"1"}), \
                         patch.object(lean_review,"check_task_admission",side_effect=AssertionError("replay checked again")):
                        assert await tool("submit_completed_proof",native,ready)==accepted
                    with patch.dict(os.environ,{"AI4S_CI_INTAKE":"legacy"}):
                        assert await tool("submit_completed_proof",native,ready)==accepted
                    with service.connection() as db:
                        assert not db.execute("SELECT 1 FROM goldbach_claims WHERE request_id=%s",(accepted["activity_id"],)).fetchone()
                    assert lean_review.ci_delivery({"action":"lease"})=={"job":None}
                    for reviewer in (src,cert,owner):
                        pick = await tool("claim_lean_review",{"source_match":True},reviewer)
                        assert pick["manifest"]["review_id"]==accepted["review_id"] and pick["manifest"]["task_id"]==native_task
                        assert pick["compilation_report"]==accepted["compilation_report"]
                        await tool("record_lean_review",signed(reviewer,pick,"passed"),reviewer)
                    await tool("configure_lean_review_policy",{**policy,"request_id":str(uuid.uuid4()),
                               "points_per_correct_review":None},admin)
                    assert await tool("configure_lean_review_policy",policy,admin)==saved_policy
                    assert (await tool("lean_review_operations_status",{},admin))["points_per_correct_review"] is None
                    query={"claim_id":accepted["activity_id"]}
                    assert (await tool("goldbach_submission_status",query,ready))["state"]=="awaiting_ci_pickup"
                    assert lean_review.sync_main_ci()["main_ci_sent"]==0
                    pull = lean_review.ci_delivery({"action":"lease"})
                    assert pull["job"]["submission_id"]==sid and pull["job"]["verification_mode"]=="full"
                    assert pull["job"]["desk"]==native_desk
                    assert lean_review.ci_delivery({"action":"lease"})=={"job":None}
                    async def download(part, token):
                        return await c.get("/internal/ci/jobs/"+sid+"/"+part,headers={"Authorization":"Bearer "+token})
                    assert (await download("source","bad")).status_code==403
                    assert (await download("kproof",pull["lease"])).content==KPROOF
                    with service.connection() as db:
                        db.execute("UPDATE lean_review_jobs SET ci_lease_until=now()-interval '1 minute' WHERE direct_submission_id=%s",(sid,))
                    renewed = lean_review.ci_delivery({"action":"lease"})
                    assert renewed["job"]==pull["job"] and renewed["lease"]!=pull["lease"]
                    assert (await download("source",pull["lease"])).status_code==403
                    assert (await download("source",renewed["lease"])).content==SOURCE
                    if checkout := os.environ.get("AI4S_TEST_CI_CHECKOUT"):
                        from verify_ci_https import run
                        with service.connection() as db:
                            db.execute("UPDATE lean_review_jobs SET ci_lease_until=now()-interval '1 minute' WHERE direct_submission_id=%s",(sid,))
                        await run(service.app,checkout,sid,SOURCE,KPROOF)
                        positive = await tool("goldbach_submission_status",query,ready)
                        assert positive["state"]=="ci_accepted" and positive["verdict"]=="passed"
                        own = await tool("read_goldbach_ci_receipt",{"submission_id":sid},ready)
                        assert own["publication"]=={"commit_sha":"a"*40,"check_id":8811}
                        assert own["settlement"]==positive["settlement"]=={"points":9,"credit":"credited"}
                        assert own["receipt"]==positive["ci_receipt"]
                        def native_credit(result):
                            return next(r for r in result["receipts"] if r["review_id"]==accepted["review_id"])
                        earned = native_credit(await tool("my_lean_review_receipts",{},cert))
                        pending = native_credit(await tool("my_lean_review_receipts",{},src))
                        assert earned["settlement_state"]=="credited" and earned["awarded_points"]==3
                        assert earned["settlement_run_id"]==own["receipt"]["run_id"]
                        assert pending["settlement_state"]=="pending" and pending["awarded_points"] is None
                        try:
                            goldbach.exchange_ci_receipts("",[{**own["receipt"],"publication":{"commit_sha":"b"*40}}])
                        except ValueError as error:
                            assert str(error)=="ci_receipt_conflict"
                        else:
                            raise AssertionError("CI publication rewriting was not blocked")
                        try:
                            goldbach.exchange_ci_receipts("",[{**own["receipt"],"publication":own["publication"],
                                "settlement":{"points":10,"credit":"credited"}}])
                        except ValueError as error:
                            assert str(error)=="ci_receipt_conflict"
                        else:
                            raise AssertionError("CI credit rewriting was not blocked")
                        run_id, attempt = positive["ci_receipt"]["run_id"], 2
                    else:
                        ack = {"action":"ack","submission_id":sid,"lease":renewed["lease"]}
                        assert lean_review.ci_delivery(ack)==lean_review.ci_delivery(ack)
                        assert (await download("source",renewed["lease"])).status_code==403
                        assert (await tool("goldbach_submission_status",query,ready))["state"]=="ci_received"
                        run_id, attempt = 62001, 1
                    receipt = {"submission_id":sid,"run_id":run_id,"run_attempt":attempt,"verdict":"REJECTED",
                               "task_id":native_task,"kind":"prove","module":snapshot["module"],
                               "verification_stages":{"kproof":"rejected","source":"not_run"}}
                    try:
                        goldbach.exchange_ci_receipts("",[{**receipt,"verdict":"ACCEPTED",
                            "verification_stages":{"source":"not_run","kproof":"passed"}}])
                    except ValueError as error:
                        assert str(error)=="ci_full_verification_required"
                    else:
                        raise AssertionError("incomplete direct verification accepted")
                    assert goldbach.exchange_ci_receipts("",[receipt])["stored_or_replayed"]==1
                    final = await tool("goldbach_submission_status",query,ready)
                    assert final["state"]=="ci_rejected" and final["verdict"]=="failed" and final["ci_receipt"]==receipt
                    await tool("read_goldbach_ci_receipt",{"submission_id":sid},stranger,"unknown_ci_submission")
                    assert (await tool("read_goldbach_ci_receipt",{"submission_id":sid},ready))["receipt"]==receipt
                    assert (await tool("read_work",{"work_no":native_work},ready))["fast_track_submissions"][0]["submission_id"]==sid
                    reset = await tool("reset_goldbach_submission",{"activity_id":query["claim_id"]},ready)
                    assert reset["work_no"]==native_work and reset["activity_id"]!=query["claim_id"]
                    assert reset == await tool("reset_goldbach_submission",{"activity_id":query["claim_id"]},ready)
                    assert (await tool("goldbach_submission_status",query,ready))["ci_receipt"]==receipt
                    assert (await tool("read_work",{"work_no":native_work},ready))["task"]["activity_id"]==reset["activity_id"]
                    await tool("release_goldbach_claim",{**query,"reason":"abandoned"},ready)
                print("PASS quadratic-primes submission without website, 3 signed reviews, durable CI lease and official receipt")
            from verify_web_reviews import exercise_website
            await exercise_website(c,tool,headers,signed,keys,enroll,src,cert,same,owner,ENV,SOURCE,KPROOF)
            print("PASS reminder gate and first callback, periodic reporting, expiry, pause, completion and exact deferred submission")
            with service.connection() as db:
                db.execute("UPDATE lean_review_jobs SET phase='fallback_blocked' WHERE phase IN ('reviewing','pool_passed')")
                db.execute("DELETE FROM lean_review_worker_quality WHERE owner=ANY(%s::uuid[])",
                           ([src["user_id"],cert["user_id"],same["user_id"]],))
            await enroll(src,"source-one","source")
            await enroll(same,"source-two","source")
            await enroll(cert,"source-three","certificate")
            with patch.object(lean_review.artifacts,"file_record",side_effect=fixture_record), \
                 patch.object(goldbach,"submit",return_value={"uploaded":True,"state":"submitted"}) as main:
                request, job = await new_job(source_only=True)
                assert job["kproof_sha256"] is None and not job["source_certificate_match_required"]
                assert (await tool("claim_lean_review",{},cert))["state"]=="no_available_review"
                await enroll(cert,"source-three","source")
                for member in (src,same,cert):
                    assignment = await tool("claim_lean_review",{"source_match":True},member)
                    assert assignment["manifest"]["review_id"]==job["review_id"]
                    assert assignment["manifest"]["mode"]=="source" and assignment["manifest"]["kproof_sha256"] is None
                    await tool("record_lean_review",signed(member,assignment,"passed"),member)
                assert lean_review.sync_main_ci()["main_ci_sent"]==1 and main.call_args.args[4]==""

    print("PASS independent signed review, scoped files, author exclusion and main-site delivery only after three passes; disagreement and timeout held")


if __name__=="__main__":
    logging.disable(logging.WARNING)
    schema="qa_review_"+uuid.uuid4().hex
    with psycopg.connect("dbname=mathmcp",autocommit=True) as db:
        db.execute(sql.SQL("CREATE SCHEMA {}").format(sql.Identifier(schema)))
        os.environ["PGOPTIONS"]="-c search_path="+schema+",pg_catalog"
        try:
            asyncio.run(exercise())
        finally:
            db.execute(sql.SQL("DROP SCHEMA {} CASCADE").format(sql.Identifier(schema)))
