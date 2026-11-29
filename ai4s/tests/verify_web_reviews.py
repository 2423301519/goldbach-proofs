"""Website-only private input, three signed member decisions, and cross-origin identity tests."""
import asyncio
import hashlib
import hmac
import json
import os
from pathlib import Path
import secrets
import sys
import tempfile
import time
from unittest.mock import patch

import service

async def exercise_website(client,tool,headers,signed,keys,enroll,src,cert,same,author,environment,source,kproof):
    with service.connection() as db:
        for uid,member in enumerate((src,cert,same),8001):
            db.execute("INSERT INTO goldbach_links VALUES (%s,%s,%s,%s,%s)",
                       (member["user_id"],uid,f"web-reviewer-{uid}",b"fixture",0))
            db.execute("INSERT INTO github_verified_bindings VALUES (%s,%s)",(member["binding_id"],uid))
        db.execute("INSERT INTO github_verified_bindings VALUES (%s,7010)",(author["binding_id"],))
        db.execute("UPDATE lean_review_jobs SET phase='fallback_blocked' WHERE phase='reviewing'")
    await enroll(same,"source-three","source")
    store={}
    def objects(method,key,*,content,size,sha=None,version=None):
        if method=="PUT":
            assert key not in store
            store[key]=content.read()
            return "version-1"
        assert version=="version-1"
        content.write(store[key])
        return len(store[key])
    with tempfile.TemporaryDirectory() as tmp, patch.object(service.web_review,"SEGMENT_SIZE",8):
        key=secrets.token_bytes(32).hex().encode()
        path=Path(tmp)/"key"
        path.write_bytes(key)
        with patch.dict(os.environ,{"AI4S_CI_INTAKE_KEY_FILE":str(path)}),patch.object(service.artifacts,"gateway",side_effect=objects):
            async def register(job):
                payload=json.dumps({"action":"website_register","job":job}).encode()
                stamp=str(int(time.time()))
                signature=hmac.new(key,b"ai4s-ci-intake-v1\n"+stamp.encode()+b"\n"+payload,hashlib.sha256).hexdigest()
                return await client.post("/internal/ci/jobs",content=payload,
                    headers={"X-AI4S-Time":stamp,"X-AI4S-Signature":signature})
            async def send(job,part,raw):
                stamp=str(int(time.time()))
                sid=job["submission_id"]
                sha=hashlib.sha256(raw).hexdigest()
                payload="\n".join(("ai4s-ci-web-input-v1",stamp,sid,part,str(len(raw)),sha)).encode()
                return await client.put(f"/internal/ci/web/{sid}/{part}",content=raw,headers={"X-AI4S-Time":stamp,
                    "X-AI4S-SHA256":sha,"X-AI4S-Signature":hmac.new(key,payload,hashlib.sha256).hexdigest()})
            # An MCP submission that traverses the website keeps its original reviewer signatures.
            from psycopg.rows import dict_row
            with service.connection() as conn:
                db=conn.cursor(row_factory=dict_row)
                bridge=db.execute("""SELECT j.*,c.package,c.desk,c.kind,c.handle FROM lean_review_jobs j
                    JOIN goldbach_claims c ON c.id=j.claim_id WHERE j.acceptance IS NOT NULL AND c.owner=%s
                    AND j.phase='fallback_sent' ORDER BY j.created_at LIMIT 1""",(author["user_id"],)).fetchone()
                assert bridge
                sid="f"*40
                db.execute("""INSERT INTO goldbach_submissions(claim_id,binding_id,request_id,source_version,kproof_version,
                    proof_sha256,agent,upstream_id) VALUES (%s,%s,%s,%s,%s,%s,'{}',%s)
                    ON CONFLICT(claim_id) DO UPDATE SET upstream_id=excluded.upstream_id""",
                    (bridge["claim_id"],bridge["binding_id"],bridge["request_id"],bridge["source_version"],
                     bridge["kproof_version"],bridge["source_sha256"],sid))
                descriptor={**bridge["package"],"imports":bridge["package"].get("imports",[])}
                db.execute("UPDATE goldbach_claims SET package=jsonb_set(package,'{imports}','[]') WHERE id=%s",(bridge["claim_id"],))
                job={k:descriptor[k] for k in ("task_id","file","module","statement","statement_sha256","imports")}
                job.update(submission_id=sid,desk=bridge["desk"],kind=bridge["kind"],contributor_uid=7010,
                           contributor_handle=bridge["handle"],source_sha256=bridge["source_sha256"],
                           kproof_sha256=bridge["kproof_sha256"],environment_sha256=environment)
            reuse=(await register(job)).json()
            assert reuse["state"]=="approved" and reuse["job"]["review_id"]==str(bridge["id"])
            assert len(reuse["job"]["unanimous_reviews"])==3
            assert (await register({**job,"source_sha256":"f"*64})).status_code==400
            with service.connection() as conn:
                assert not conn.execute("SELECT 1 FROM goldbach_web_intakes WHERE submission_id=%s",(sid,)).fetchone()
            with service.connection() as db:
                db.execute("UPDATE lean_review_policy SET max_per_owner_hour=1")
            limited=await register({**job,"submission_id":"6"*40})
            assert limited.json().get("reason")=="goldbach_hourly_submission_limit",limited.text
            with service.connection() as db:
                db.execute("UPDATE lean_review_policy SET max_per_owner_hour=NULL")
                assert not db.execute("SELECT 1 FROM goldbach_web_intakes WHERE submission_id=%s",("6"*40,)).fetchone()
            for case,with_cert in enumerate((True,False,True)):
                job={"submission_id":str(case+2)*40,"desk":"goldbach","kind":"prove","task_id":"L-web-shared",
                     "module":"Conjectures.Test","file":"lean/Conjectures/Test.lean","imports":[],"statement":"True",
                     "statement_sha256":hashlib.sha256(b"True").hexdigest(),"source_sha256":hashlib.sha256(source).hexdigest(),
                     "kproof_sha256":hashlib.sha256(kproof).hexdigest() if with_cert else None,
                     "contributor_uid":7010,"contributor_handle":"Fixture","environment_sha256":environment}
                response=await register(job)
                assert response.status_code==200,response.text
                assert response.json()["missing"]==(["source","kproof"] if with_cert else ["source"])
                assert (await register({**job,"contributor_uid":777})).status_code==400
                assert (await send(job,"source",b"not the submitted source")).status_code==409
                duplicates=await asyncio.gather(send(job,"source",source),send(job,"source",source))
                assert all(reply.status_code==200 for reply in duplicates)
                if with_cert:
                    assert (await register(job)).json()["missing"]==["kproof"]
                    assert (await send(job,"kproof",kproof)).status_code==200
                simultaneous=await asyncio.gather(register(job),register(job))
                submitted=simultaneous[0].json()
                assert submitted==simultaneous[1].json()
                assert submitted["state"]=="reviewing"
                assert (await register(job)).json()==submitted
                assert (await tool("claim_lean_review",{"source_match":True},author))["state"]=="no_available_review"
                if not with_cert:
                    assert (await tool("claim_lean_review",{},cert))["state"]=="no_available_review"
                    await enroll(cert,"certificate-one","source")
                for i,reviewer in enumerate((src,cert,same)):
                    assigned=await tool("claim_lean_review",{"source_match":True},reviewer)
                    assert assigned["manifest"]["review_id"]==submitted["review_id"],assigned
                    res=await client.get(assigned["source_download"],headers=headers(reviewer))
                    assert res.content==source,res.text
                    if with_cert and reviewer==cert:
                        assert (await client.get(assigned["kproof_download"],headers=headers(reviewer))).content==kproof
                    verdict="failed" if case==2 and i==1 else "passed"
                    await tool("record_lean_review",signed(reviewer,assigned,verdict),reviewer)
                    if i<2:
                        assert (await register(job)).json()["state"]=="reviewing"
                decision=(await register(job)).json()
                if case==2:
                    assert decision=={"state":"held","reason":"pool_disagreed"},decision
                else:
                    assert decision["state"]=="approved",decision
                    assert len(decision["job"]["unanimous_reviews"])==3
                    if checkout:=os.getenv("AI4S_TEST_CI_CHECKOUT"):
                        sys.path.insert(0,str(Path(checkout)/"deploy/jenkins"))
                        from ai4s_web_reviews import check_packet
                        check_packet(decision["job"],job)
                query={"claim_id":job["submission_id"]}
                personal=await tool("goldbach_submission_status",query,author)
                assert personal["state"]==("review_not_released" if case==2 else "awaiting_ci_verdict")
                await tool("goldbach_submission_status",query,src,"unknown_ci_submission")
                if case!=2:
                    formal={"submission_id":job["submission_id"],"run_id":90000+case,"run_attempt":1,
                            "verdict":"ACCEPTED","task_id":job["task_id"],"kind":job["kind"],"module":job["module"],
                            "verification_stages":{"kproof":"passed" if with_cert else "not_run","source":"passed"}}
                    service.goldbach.exchange_ci_receipts("",[formal])
                    assert (await tool("goldbach_submission_status",query,author))["receipt"]==formal
                if not with_cert:
                    await enroll(cert,"certificate-one","certificate")
            with service.connection() as db:
                assert db.execute("SELECT count(*) FROM lean_review_jobs WHERE web_submission_id IS NOT NULL").fetchone()[0]==3
            if checkout:=os.getenv("AI4S_TEST_CI_CHECKOUT"):
                from verify_ci_https import public_pr_round_trip,website_round_trip
                job={**job,"submission_id":"7"*40}
                async def cast_vote(index):
                    reviewer=(src,cert,same)[index]
                    assigned=await tool("claim_lean_review",{"source_match":True},reviewer)
                    assert (await client.get(assigned["source_download"],headers=headers(reviewer))).content==source
                    if reviewer==cert:
                        assert (await client.get(assigned["kproof_download"],headers=headers(reviewer))).content==kproof
                    await tool("record_lean_review",signed(reviewer,assigned,"passed"),reviewer)
                await website_round_trip(service.app,checkout,path,job,source,kproof,cast_vote)
                await enroll(cert,"certificate-one","source")
                pr_fixture={**job,"kproof_sha256":None}
                async def cast_pr_vote(index,revision,sid):
                    query={"claim_id":sid}
                    reviewer=(src,cert,same)[index]
                    status=await tool("goldbach_submission_status",query,author)
                    assert status["github_pr"]==revision and status["origin"]=="goldbach_github_pr"
                    assigned=await tool("claim_lean_review",{"source_match":True},reviewer)
                    assert assigned["manifest"]["github_pr"]==revision
                    assert assigned["manifest"]["mode"]=="source" and assigned["kproof_download"] is None
                    assert (await client.get(assigned["source_download"],headers=headers(reviewer))).content==source
                    await tool("record_lean_review",signed(reviewer,assigned,"passed"),reviewer)
                receipt=await public_pr_round_trip(service.app,checkout,path,pr_fixture,source,cast_pr_vote)
                altered={**receipt,"github_pr":{**receipt["github_pr"],"head_sha":"d"*40}}
                try:
                    service.goldbach.exchange_ci_receipts("",[altered])
                except ValueError as error:
                    assert str(error)=="ci_pr_revision_mismatch"
                else:
                    raise AssertionError("Mismatched PR revision accepted as an official receipt")
                service.goldbach.exchange_ci_receipts("",[receipt])
                personal=await tool("goldbach_submission_status",{"claim_id":receipt["submission_id"]},author)
                assert personal["receipt"]==receipt and personal["state"]=="ci_accepted"
                await enroll(cert,"certificate-one","certificate")
                if os.getenv("AI4S_TEST_KERNEL_CONTAINER"):
                    from verify_ci_proof_votes import exercise
                    await exercise(service.app,checkout,path,client,tool,headers,keys,enroll,src,cert,same,environment)
    with service.connection() as db:
        count=db.execute("SELECT count(*) FROM lean_review_jobs WHERE web_submission_id IS NOT NULL").fetchone()[0]
        db.execute(Path("schema.sql").read_text())
        assert db.execute("SELECT count(*) FROM lean_review_jobs WHERE web_submission_id IS NOT NULL").fetchone()[0]==count
    print("PASS website private uploads, certificate and source-only cases, author exclusion, unanimous release and split hold")
