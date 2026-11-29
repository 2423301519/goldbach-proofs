"""Drive two real Lean outcomes through an isolated MCP and a substitute Desk.

Run in the deployed runtime with /cases bound to the pinned-container results.
Include Pass.kproof exported by checklemma from Pass.lean. QA_FIXED records
identify the synthetic OSS object versions for exact cleanup by the operator.
"""

import asyncio
import gzip
import hashlib
import json
import logging
import os
import secrets
import struct
import sys
import time
import uuid
from pathlib import Path
from unittest.mock import patch

import httpx
import psycopg
from cryptography.fernet import Fernet
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
from psycopg import sql
from psycopg.types.json import Jsonb

sys.path.insert(0, os.getcwd())
import goldbach
import lean_review
import service
from login import ISSUER

CASES = Path("/cases")
PROFILE = "c" * 64
ENVIRONMENT = "d" * 64
DESK = "goldbach"


def sha(data):
    return hashlib.sha256(data).hexdigest()


class Trial:
    def __init__(self, name, statement):
        self.name = name
        self.statement = statement
        self.module = f"Conjectures.AI4SAcceptance.{name}"
        self.task = f"L-goldbach-ai4s-acceptance-{name.lower()}"
        self.source = (CASES / f"{name}.lean").read_bytes()
        self.source_sha256 = sha(self.source)
        self.statement_sha256 = sha(statement.encode())
        self.receipts = {}
        self.expected = "passed" if name == "Pass" else "failed"
        self.kproof = (CASES / f"{name}.kproof").read_bytes() if self.expected == "passed" else None
        if self.kproof is not None:
            assert self.kproof.startswith(goldbach.KPROOF_MAGIC)
        for runner in ("member-a", "member-b", "ci-fixture"):
            stem = CASES / f"{runner}.{name}"
            exit_code = int(Path(str(stem) + ".exit").read_text())
            log = Path(str(stem) + ".log").read_bytes()
            assert exit_code == (0 if self.expected == "passed" else 1)
            assert exit_code == 0 or b"type mismatch" in log.lower()
            self.receipts[runner] = sha(json.dumps({"case": self.task, "runner": runner,
                "exit_code": exit_code, "source_sha256": self.source_sha256,
                "lean_output_sha256": sha(log)}, sort_keys=True).encode())


class SubstituteDesk:
    def __init__(self, trials):
        self.trials = {trial.task: trial for trial in trials}
        self.by_lease = {}
        self.by_ticket = {}
        self.submitted = []

    def request(self, method, url, *, headers=None, payload=None, body=None, timeout=12):
        if url == goldbach.UPLOAD_URL:
            record = self.by_ticket[headers["X-Goldbach-Upload-Ticket"]]
            trial = self.trials[record["gap"]]
            raw = b"".join(body)
            assert len(raw) == int(headers["Content-Length"])
            assert gzip.decompress(raw) == (b"GBDL\x01" + struct.pack("<I", len(trial.source))
                                            + trial.source + struct.pack("<I", len(trial.kproof)) + trial.kproof)
            record.update(state="checking", run_id=1000 + len(self.submitted))
            self.submitted.append(record)
            return {"accepted": True, "submission_id": record["submission_id"], "fast_track": True}
        action = url.rsplit("/", 1)[-1]
        assert method == "POST" and url == goldbach.desk_url(DESK, action)
        if action == "claim":
            trial = self.trials[payload["gap"]]
            assert payload["kind"] == "prove"
            token = payload["token"]
            self.by_lease[token] = {"gap": trial.task, "kind": "prove", "handle": payload["handle"],
                                     "state": "working"}
            return {"kind": "prove", "lease": {"token": token, "expires_at": int(time.time()) + 7200},
                    "gap": {"id": trial.task, "statement": trial.statement, "module": trial.module,
                            "file": "lean/" + trial.module.replace(".", "/") + ".lean", "imports": [], "points": 3}}
        lease = headers["Authorization"].removeprefix("Bearer ")
        record = self.by_lease[lease]
        if action == "status":
            return dict(record)
        assert action == "submit"
        trial = self.trials[record["gap"]]
        assert payload["source_sha256"] == trial.source_sha256
        assert payload["kproof_sha256"] == sha(trial.kproof)
        receipt = uuid.uuid4().hex + "deadbeef"
        ticket = f"fixture.{receipt}"
        self.by_ticket[ticket] = record
        record.update(state="submitted", submission_id=receipt, points=4)
        return {"private": True, "submission_id": receipt, "points": 4, "throttled": False,
                "upload_url": goldbach.UPLOAD_URL, "upload_ticket": ticket}

    def finish(self, trial):
        record = next(item for item in self.submitted if item["gap"] == trial.task)
        verdict = "ACCEPTED" if trial.expected == "passed" else "REJECTED"
        assert trial.receipts["ci-fixture"]
        record.update(state=verdict.lower(), verdict=verdict)


async def verify():
    trials = [Trial("Pass", "(2 : Nat) + 3 = 5"), Trial("Reject", "(3 : Nat) + 4 = 7")]
    desk = SubstituteDesk(trials)
    cipher = Fernet(Fernet.generate_key())
    with service.connection() as db:
        db.execute(Path("schema.sql").read_text())
        for trial in trials:
            db.execute("""INSERT INTO catalogue_tasks(desk,task_id,title,statement,statement_hash,upstream_verified)
                VALUES(%s,%s,%s,%s,%s,false)""", (DESK, trial.task, trial.name, trial.statement, trial.statement_sha256))
    with patch.object(goldbach, "box", return_value=cipher), patch.object(goldbach, "json_request", side_effect=desk.request):
        async with service.transport.router.lifespan_context(service.transport):
            async with httpx.AsyncClient(transport=httpx.ASGITransport(app=service.app), base_url=ISSUER,
                                      headers={"Accept": "application/json, text/event-stream"}) as client:
                def auth(account):
                    return {"Authorization": "Bearer " + account["token"]}

                async def account(label, role):
                    params = {"username": label, "password": secrets.token_urlsafe(26), "agent": label}
                    assert (await client.post("/account/register", json=params)).status_code == 201
                    response = await client.post("/account/bind", json=params)
                    assert response.status_code == 201
                    bound = response.json()
                    if role == "admin":
                        with service.connection() as db:
                            db.execute("""INSERT INTO goldbach_links(owner,github_uid,handle,contributor,expires_at)
                                VALUES (%s,7003,'fixture-admin',%s,0)""",(bound["user_id"],b"test"))
                            db.execute("INSERT INTO github_role_grants VALUES (7003,'admin')")
                            db.execute("INSERT INTO github_verified_bindings VALUES (%s,7003)",(bound["binding_id"],))
                    return bound

                async def tool(name, args, actor, error=None):
                    req = {"jsonrpc": "2.0", "id": 1, "method": "tools/call", "params": {"name": name, "arguments": args}}
                    response = await client.post("/mcp", json=req, headers=auth(actor))
                    response.raise_for_status()
                    result = response.json()["result"]
                    if error:
                        assert result.get("isError") and error in result["content"][0]["text"], (name, result)
                        return
                    assert not result.get("isError"), (name, result.get("content"))
                    return result.get("structuredContent") or json.loads(result["content"][0]["text"])

                author = await account("qa.case.author", "participant")
                admin = await account("qa.case.admin", "admin")
                members = {runner: (await account(f"qa.case.{runner}", "participant"), Ed25519PrivateKey.generate())
                           for runner in ("member-a", "member-b")}
                status = await tool("onboarding_status", {}, author)
                assert status["work_enabled"] and status["review_environment"]["status"] == "awaiting_ci_manifest"
                with service.connection() as db:
                    db.execute("INSERT INTO ci_manifests VALUES(%s,true,%s)", (ENVIRONMENT, Jsonb({"scope": "QA only"})))
                    for bound in (author, *(pair[0] for pair in members.values())):
                        db.execute("INSERT INTO ci_attestations VALUES(%s,%s,now()+interval '1 hour',%s)",
                                   (bound["binding_id"], ENVIRONMENT, str(uuid.uuid4())))
                    db.execute("INSERT INTO goldbach_links VALUES(%s,%s,%s,%s,%s)",
                               (author["user_id"], 123456, "ai4s-qa", cipher.encrypt(b"fixture-only"), int(time.time()) + 7200))
                for runner, (member, key) in members.items():
                    await tool("configure_lean_review_worker", {"user_id": member["user_id"], "pool": runner,
                        "mode": "source", "public_key": key.public_key().public_bytes_raw().hex(),
                        "verifier_sha256": PROFILE}, admin)

                work = await tool("create_work", {"title": "Two independent Lean acceptance cases", "request_id": str(uuid.uuid4())}, author)
                number = int(work["work_no"].rsplit("-", 1)[-1])
                async def upload(name, content):
                    digest = sha(content)
                    plan = await tool("prepare_work_file", {"work_no": work["work_no"], "name": name,
                        "sha256": digest, "size_bytes": len(content), "request_id": str(uuid.uuid4())}, author)
                    object_key = f"ai4s/works/{number}/" + plan["upload_path"].split("/")[-1]
                    print("QA_OBJECT", json.dumps({"key": object_key, "size": len(content), "sha256": digest}), flush=True)
                    sent = await client.put(plan["upload_path"], content=content, headers=auth(author))
                    assert sent.status_code == 200, sent.status_code
                    with service.connection() as db:
                        version = db.execute("SELECT object_version FROM ai4s_file_versions WHERE object_key=%s", (object_key,)).fetchone()[0]
                    print("QA_FIXED", json.dumps({"key": object_key, "version": version, "size": len(content),
                                                 "sha256": digest}), flush=True)
                    return sent.json()["file_version"]

                for trial in trials:
                    claim = await tool("claim_goldbach_task", {"desk": DESK, "candidates": [trial.task],
                        "request_id": str(uuid.uuid4())}, author)
                    assert claim["statement_sha256"] == trial.statement_sha256
                    source_version = await upload(f"{trial.name}.lean", trial.source)
                    request = {"claim_id": claim["claim_id"], "source_file_version": source_version,
                        "request_id": str(uuid.uuid4()), "model": "lean-v4.36.0", "harness": "codex"}
                    if trial.kproof is None:
                        source_only = await tool("submit_goldbach_proof", request, author)
                        assert source_only["state"]=="reviewing" and source_only["kproof_sha256"] is None
                        assert lean_review.sync_main_ci()["main_ci_sent"] == 0
                        print("CASE_PASS", json.dumps({"case": trial.name, "state": "awaiting_three_source_reviews"}), flush=True)
                        continue
                    request["kproof_file_version"] = await upload(f"{trial.name}.kproof", trial.kproof)
                    proof = await tool("submit_goldbach_proof", request, author)
                    assert proof["state"] == "reviewing"
                    for runner, (member, private) in members.items():
                        job = await tool("claim_lean_review", {}, member)
                        fields = job["manifest"]
                        assert fields["review_id"] == proof["review_id"] and fields["source_sha256"] == trial.source_sha256
                        download = await client.get(job["source_download"], headers=auth(member))
                        assert download.status_code == 200 and download.content == trial.source
                        evidence = trial.receipts[runner]
                        signed = private.sign(lean_review.canonical_receipt(
                            {**fields, "verdict": trial.expected, "evidence_sha256": evidence})).hex()
                        await tool("record_lean_review", {"assignment_id": fields["assignment_id"], "verdict": trial.expected,
                            "evidence_sha256": evidence, "signature": signed}, member)
                    query = {"claim_id": claim["claim_id"]}
                    review = await tool("goldbach_submission_status", query, author)
                    assert review["state"] == "main_ci_queued" and review["pool_verdict"] == trial.expected and review["verdict"] is None
                    assert lean_review.sync_main_ci()["main_ci_sent"] == 1
                    checking = await tool("goldbach_submission_status", query, author)
                    assert checking["main_site"]["state"] == "checking" and checking["verdict"] is None
                    assert checking["main_site"]["queue"] == "fast_track"
                    desk.finish(trial)
                    with service.connection() as db:
                        db.execute("UPDATE goldbach_submissions SET checked_at=NULL,last_attempt=NULL WHERE claim_id=%s", (claim["claim_id"],))
                    assert goldbach.sync_pending()["refresh_errors"] == 0
                    final = await tool("goldbach_submission_status", query, author)
                    assert final["verdict"] == trial.expected and final["pool_verdict"] == trial.expected
                    assert len(final["pool_results"]) == 2 and final["main_site"]["points_locked"] == 4
                    print("CASE_PASS", json.dumps({"case": trial.name, "member_results": final["pool_verdict"],
                                                  "substitute_ci_result": final["verdict"], "sha256": trial.source_sha256}), flush=True)
                assert len(desk.submitted) == 1 and lean_review.sync_main_ci()["main_ci_sent"] == 0


if __name__ == "__main__":
    logging.disable(logging.WARNING)
    schema = "qa_two_lean_" + uuid.uuid4().hex
    with psycopg.connect("dbname=mathmcp", autocommit=True) as db:
        db.execute(sql.SQL("CREATE SCHEMA {}").format(sql.Identifier(schema)))
        os.environ["PGOPTIONS"] = "-c search_path=" + schema + ",pg_catalog"
        try:
            asyncio.run(verify())
        finally:
            db.execute(sql.SQL("DROP SCHEMA {} CASCADE").format(sql.Identifier(schema)))
