"""Optional cross-repository transport test. Uses only loopback TLS and throwaway CI state.

The CI queue, runner dispatch, SQLite outbox and MCP receiver are real. The Lean
stages in this transport test are fixtures; run proof cases on a matching node.
"""
import asyncio, hashlib, json, os, socket, sqlite3, subprocess, sys, tempfile
from contextlib import asynccontextmanager,closing
from pathlib import Path
from unittest.mock import patch

@asynccontextmanager
async def loopback(app,root):
    import uvicorn
    with socket.socket() as sock:
        pem, key=root/"local.crt",root/"tls.key"
        subprocess.run(["openssl","req","-x509","-newkey","rsa:2048","-nodes","-days","1",
                        "-subj","/CN=localhost","-addext","subjectAltName=IP:127.0.0.1",
                        "-keyout",str(key),"-out",str(pem)],check=True,capture_output=True)
        sock.bind(("127.0.0.1",0)); sock.listen()
        origin="https://127.0.0.1:"+str(sock.getsockname()[1])
        opts=uvicorn.Config(app,ssl_keyfile=str(key),ssl_certfile=str(pem),lifespan="off",log_level="error")
        server=uvicorn.Server(opts)
        worker=asyncio.create_task(server.serve(sockets=[sock]))
        try:
            for _ in range(120):
                if server.started: break
                await asyncio.sleep(.025)
            assert server.started
            yield origin,pem
        finally:
            server.should_exit=True
            await worker


async def run(app, checkout, sid, source, cert):
    script = Path(checkout).resolve(strict=True) / "deploy/jenkins/ai4s_intake.py"
    sys.path.insert(0,str(script.parent))
    import event_jobs, formal_proof, desk_outbox
    from unittest.mock import MagicMock
    with tempfile.TemporaryDirectory() as d:
        root=Path(d)
        keyfile=root/"service.key"
        keyfile.write_bytes(os.urandom(32).hex().encode())
        receiptkey=root/"receipt.key"
        receiptkey.write_text(os.urandom(32).hex())
        database=root/"ci.sqlite"
        with closing(sqlite3.connect(database)) as db:
            event_jobs.initialize(db)
        async with loopback(app,root) as (origin,pem):
            with patch.dict(os.environ,{"AI4S_CI_INTAKE_KEY_FILE":str(keyfile),"AI4S_CI_RECEIPT_KEY_FILE":str(receiptkey)}):
                env={**os.environ,"NO_PROXY":"127.0.0.1","SSL_CERT_FILE":str(pem),"no_proxy":"127.0.0.1"}
                cmd=[sys.executable,str(script),"--origin",origin,"--key-file",str(keyfile),"--spool",str(root/"spool"),"--database",str(database)]
                one=await asyncio.to_thread(subprocess.run,cmd,env=env,capture_output=True,text=True,check=True)
                assert "CI intake confirmed "+sid in one.stdout,one
                dest=root/"spool"/sid
                job=json.loads((dest/"job.json").read_text())
                assert job["submission_id"]==sid and (dest/"proof.lean").read_bytes()==source and (dest/"proof.kproof").read_bytes()==cert
                two=await asyncio.to_thread(subprocess.run,cmd,env=env,capture_output=True,text=True,check=True)
                assert two.stdout.strip()=="No CI job"
                with closing(sqlite3.connect(database)) as db:
                    row=db.execute("SELECT id FROM ci_jobs WHERE sha=?",(sid,)).fetchone()
                    assert row
                    with patch.dict(os.environ,{"AI4S_CI_INBOX":str(root/"spool"),"AI4S_CI_BASELINE_SHA256":job["environment_sha256"]}), \
                         patch.object(formal_proof,"prepare_bundle",return_value=job["file"]), \
                         patch.object(formal_proof,"verify",return_value={"fixture":True}):
                        r=formal_proof.judge(db,None,row[0],root,root,root,root,desk_url=None,secret=b"",kproof_worker=MagicMock())
                        assert r
                        desk_outbox.drain(db,"https://local.invalid",b"unused")
                relay=[sys.executable,str(script.with_name("ai4s_receipts.py")),"--origin",origin,"--database",str(database),"--key-file",str(receiptkey)]
                for _ in range(2):
                    delivered=await asyncio.to_thread(subprocess.run,relay,env=env,capture_output=True,text=True,check=True)
                    assert "acknowledged 1" in delivered.stdout
                with closing(sqlite3.connect(database)) as db, db:
                    db.execute("CREATE TABLE ai4s_published (run_id INTEGER PRIMARY KEY, commit_sha TEXT, check_id INTEGER)")
                    db.execute("INSERT INTO ai4s_published VALUES (?,?,?)",(r,"a"*40,8811))
                for _ in range(2):
                    delivered=await asyncio.to_thread(subprocess.run,relay,env=env,capture_output=True,text=True,check=True)
                    assert "acknowledged 1" in delivered.stdout
                with closing(sqlite3.connect(database)) as db, db:
                    db.execute("CREATE TABLE ai4s_settled (run_id INTEGER PRIMARY KEY, points INTEGER, credit TEXT)")
                    db.execute("INSERT INTO ai4s_settled VALUES (?,?,?)",(r,9,"credited"))
                for _ in range(2):
                    delivered=await asyncio.to_thread(subprocess.run,relay,env=env,capture_output=True,text=True,check=True)
                    assert "acknowledged 1" in delivered.stdout
                print("PASS official queue and outbox round-trip across two live TLS endpoints, test verifier")
                print("PASS signed publication and points arrive after verdict, with idempotent replay")
                print("PASS actual outbound HTTPS worker, scoped source + KProof streaming, durable hashed spool, acknowledged once")


async def website_round_trip(app, checkout, keyfile, job, source, certificate, cast_vote, *, accept=True):
    import base64
    import hmac
    import http.client
    import importlib.util
    import time
    from http.server import ThreadingHTTPServer
    from threading import Thread
    from unittest.mock import MagicMock

    folder=Path(checkout).resolve(strict=True)/"deploy/jenkins"
    sys.path.insert(0,str(folder))
    import ai4s_web_reviews, event_jobs, jenkins_dispatch
    spec=importlib.util.spec_from_file_location("website_qa_receiver",folder/"receive-webhook.py")
    webhook=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(webhook)

    with tempfile.TemporaryDirectory() as temp:
        root=Path(temp)
        database=root/"ci.sqlite"
        sid=job["submission_id"]
        ticket={**job,"v":1,"problem":job["desk"],"gap":job["task_id"],"handle":job["contributor_handle"],
                "github_uid":job["contributor_uid"],"expires_at":int(time.time())+600,"throttled":False}
        for field in ("desk","task_id","contributor_handle","contributor_uid","environment_sha256"):
            del ticket[field]
        encoded=base64.urlsafe_b64encode(json.dumps(ticket).encode()).decode().rstrip("=")
        secret=os.urandom(32)
        signed=encoded+"."+hmac.new(secret,encoded.encode(),hashlib.sha256).hexdigest()
        body=webhook.pack_submission_bundle(source,certificate)
        receiver=ThreadingHTTPServer(("127.0.0.1",0),webhook.Receiver)
        receiver.desk_secret=secret
        receiver.database=str(database)
        receiver.submissions_dir=root/"submissions"
        worker=Thread(target=receiver.serve_forever,daemon=True)
        worker.start()
        try:
            with patch.dict(os.environ,{"AI4S_WEB_REVIEW":"required"}):
                conn=http.client.HTTPConnection(*receiver.server_address,timeout=5)
                try:
                    conn.request("PUT","/submissions/upload",body,{"X-Goldbach-Upload-Ticket":signed})
                    reply=conn.getresponse()
                    assert reply.status==202 and json.loads(reply.read())["member_review"]=="waiting"
                finally:
                    conn.close()
        finally:
            receiver.shutdown()
            worker.join()
            receiver.server_close()

        async with loopback(app,root) as (origin,pem):
            env={**os.environ,"SSL_CERT_FILE":str(pem),"NO_PROXY":"127.0.0.1","no_proxy":"127.0.0.1"}
            cmd=[sys.executable,str(folder/"ai4s_web_reviews.py"),"--origin",origin,"--key-file",str(keyfile),
                 "--database",str(database),"--submissions",str(receiver.submissions_dir),"--baseline",job["environment_sha256"]]
            async def sync():
                result=await asyncio.to_thread(subprocess.run,cmd,env=env,capture_output=True,text=True)
                assert result.returncode==0,result.stderr
                return result.stdout.strip()
            assert await sync()=="reviewing"
            with closing(sqlite3.connect(database)) as db:
                jenkins_dispatch.initialize(db)
                jenkins=MagicMock()
                jenkins.enqueue.return_value=12
                job_id=db.execute("SELECT id FROM ci_jobs WHERE sha=?",(sid,)).fetchone()[0]
                for i in range(3):
                    jenkins_dispatch.dispatch(db,jenkins,{"authoritative":"formal"})
                    assert not jenkins.enqueue.called
                    await cast_vote(i)
                    assert await sync()==(("approved" if accept else "held") if i==2 else "reviewing")
                jenkins_dispatch.dispatch(db,jenkins,{"authoritative":"formal"})
                if accept:
                    jenkins.enqueue.assert_called_once()
                    ai4s_web_reviews.ensure_approved(db,job_id,receiver.submissions_dir/sid,sid,job["environment_sha256"])
                else:
                    jenkins.enqueue.assert_not_called()
                    assert db.execute("SELECT state FROM ai4s_web_reviews WHERE job_id=?",(job_id,)).fetchone()==("held",)
                assert await sync()=="empty"
    print("PASS original website upload, outbound HTTPS and three signed votes:", "dispatched" if accept else "held")


async def public_pr_round_trip(app, checkout, keyfile, job, source, cast_vote):
    """Use the real member API and CI dispatcher with an isolated GitHub/Desk fixture."""
    import ssl
    from urllib.request import build_opener,HTTPSHandler
    from unittest.mock import MagicMock

    folder=Path(checkout).resolve(strict=True)/"deploy/jenkins"
    sys.path.insert(0,str(folder))
    import ai4s_intake, ai4s_receipts, ai4s_web_reviews, event_jobs, formal_proof, jenkins_dispatch
    pr,head,trigger=4929,"a"*40,5186
    revision={"number":pr,"head_sha":head,"comment_id":trigger}
    author={"id":job["contributor_uid"],"login":job["contributor_handle"],"type":"User"}
    pull={"user":author,"state":"open","head":{"sha":head},"base":{"sha":"b"*40,"ref":"main",
          "repo":{"full_name":formal_proof.REPO.removeprefix("/repos/")}}}
    comment={"id":trigger,"user":author,"body":"/goldbach-check "+job["task_id"],
             "issue_url":f"https://api.github.com{formal_proof.REPO}/issues/{pr}"}
    payload={"action":"created","issue":{"number":pr,"pull_request":{"url":"fixture"},"user":author},"comment":comment}
    github=MagicMock()
    def github_get(method,path):
        assert method=="GET"
        if path==f"{formal_proof.REPO}/pulls/{pr}":
            return pull
        assert path==f"{formal_proof.REPO}/issues/comments/{trigger}"
        return comment
    github.request.side_effect=github_get

    def prepare(app, number, expected_head, base, work):
        assert app==github and number==pr
        if pull["head"]["sha"]!=expected_head:
            raise formal_proof.StaleDelivery("PR moved")
        for name,value in (("gap.id",job["task_id"]),("statement.txt",job["statement"]),
                           ("pr.module",job["module"]),("task.kind",job["kind"])):
            (work/name).write_text(value)
        (work/"pr.json").write_text(json.dumps(pull))
        (work/"gaps.json").write_text(json.dumps({"gaps":[{"id":job["task_id"],"file":job["file"],"imports":job["imports"]}]}))
        (work/"proof.lean").write_bytes(source)
        return job["file"]

    with tempfile.TemporaryDirectory() as temp:
        root=Path(temp)
        baseline=job["environment_sha256"]
        sid=ai4s_web_reviews.pr_submission_id(pr,head,str(trigger))
        with closing(sqlite3.connect(root/"ci.sqlite")) as db, patch.dict(os.environ,{
                "AI4S_WEB_REVIEW":"required","AI4S_CI_BASELINE_SHA256":baseline}):
            event_jobs.initialize(db)
            jenkins_dispatch.initialize(db)
            assert event_jobs.enqueue_delivery(db,"github:fixture","issue_comment",payload,(),comment_head=head)==1
            assert event_jobs.enqueue_delivery(db,"desk:fixture","issue_comment",payload,(),comment_head=head)==0
            job_id,=db.execute("SELECT id FROM ci_jobs WHERE pr=? AND sha=?",(pr,head)).fetchone()
            assert db.execute("SELECT submission_id,state FROM ai4s_web_reviews WHERE job_id=?",(job_id,)).fetchone()==(sid,"waiting")
            work=root/"work"
            work.mkdir()
            with patch.object(formal_proof,"verify",side_effect=AssertionError("formal runner started before approval")):
                try:
                    formal_proof.judge(db,github,job_id,work,root,root,root,desk_url="https://example.invalid",secret=b"fixture")
                except ValueError as error:
                    assert "waiting for three" in str(error)
                else:
                    raise AssertionError("An awaiting PR reached formal verification")
            assert not db.execute("SELECT 1 FROM desk_runs").fetchone()
            async with loopback(app,root) as (origin,pem):
                opener=build_opener(HTTPSHandler(context=ssl.create_default_context(cafile=pem)))
                key=keyfile.read_bytes().strip()
                def collect(folder,number,current_head,current_trigger):
                    ai4s_web_reviews.freeze_pr(github,root,folder,number,current_head,current_trigger,
                                               baseline,"https://example.invalid",b"desk-fixture")
                async def sync():
                    # SQLite state stays on its owning thread while the loopback app handles the request.
                    def transport():
                        with closing(sqlite3.connect(root/"ci.sqlite")) as worker_db:
                            return ai4s_web_reviews.sync_one(worker_db,root,baseline,
                                lambda descriptor:ai4s_intake.control(opener,origin,key,{"action":"website_register","job":descriptor}),
                                lambda bundle,descriptor,part:ai4s_web_reviews.upload(opener,origin,key,bundle,descriptor,part),
                                prepare_pr=collect)
                    with patch("prepare_proof.prepare",side_effect=prepare),patch("desk_verdict.review_target",
                        return_value={"authorized":True,"desk":job["desk"],"github_uid":author["id"]}):
                        return await asyncio.to_thread(transport)
                assert await sync()=="reviewing"
                jenkins=MagicMock()
                jenkins.enqueue.return_value=12
                for index in range(3):
                    jenkins_dispatch.dispatch(db,jenkins,{"authoritative":"formal"})
                    jenkins.enqueue.assert_not_called()
                    await cast_vote(index,revision,sid)
                    assert await sync()==("reviewing" if index<2 else "approved")
                jenkins_dispatch.dispatch(db,jenkins,{"authoritative":"formal"})
                packet=json.loads(db.execute("SELECT packet FROM ai4s_web_reviews WHERE job_id=?",(job_id,)).fetchone()[0])
                assert not ai4s_intake.unanimous({**packet,"github_pr":{**revision,"number":pr+1}})
                jenkins.enqueue.assert_called_once()
                assert jenkins.enqueue.call_args.args[1]["CI_HEAD"]==head
                with patch.object(formal_proof,"prepare",side_effect=prepare),patch.object(formal_proof,"authorize"), \
                     patch.object(formal_proof,"precheck"),patch.object(formal_proof,"verify",return_value={"fixture":True}):
                    with patch.dict(pull["head"],{"sha":"f"*40}):
                        try:
                            formal_proof.judge(db,github,job_id,work,root,root,root,desk_url="https://example.invalid",secret=b"fixture")
                        except formal_proof.StaleDelivery:
                            pass
                        else:
                            raise AssertionError("Approvals for a prior head allowed a new PR revision")
                    formal_proof.verify.assert_not_called()
                    run=formal_proof.judge(db,github,job_id,work,root,root,root,desk_url="https://example.invalid",secret=b"fixture")
                receipt=ai4s_receipts.latest(db,sid)
                assert receipt["github_pr"]==revision and receipt["run_id"]==run and receipt["verdict"]=="ACCEPTED"
    print("PASS public PR enrollment, three signed source approvals, original Jenkins PR and SHA, and CI receipt")
    return receipt
