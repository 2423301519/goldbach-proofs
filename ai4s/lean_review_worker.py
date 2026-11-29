#!/usr/bin/env python3
"""Run one assigned review on an enrolled Linux verification node."""

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
import uuid
from functools import partial
from pathlib import Path
from urllib.parse import urlsplit

import httpx
from cryptography.hazmat.primitives import serialization
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey


def encoded(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode()


def sha_file(path):
    with path.open("rb") as data:
        return hashlib.file_digest(data,"sha256").hexdigest()


def output(*args, cwd=None):
    return subprocess.check_output(args,cwd=cwd,text=True,timeout=25).strip()


def profile(repo, toolchain):
    if output("git","status","--porcelain","--untracked-files=no",cwd=repo):
        raise ValueError("approved_goldbach_checkout_has_changes")
    revision = output("git","rev-parse","HEAD",cwd=repo)
    sys.path.insert(0,str(repo/"deploy/jenkins"))
    import verify_proof
    runtimes = json.loads(output("docker","info","--format","{{json .Runtimes}}"))
    if "runsc" not in runtimes:
        raise ValueError("runsc_runtime_required")
    lean_dir = repo/"lean"
    image_id = partial(output,"docker","image","inspect","--format","{{.Id}}")
    data = {"source_revision":revision, "proof_image":verify_proof.IMAGE,
            "runner_sha256":sha_file(Path(__file__)),
            "image_id":image_id(verify_proof.IMAGE), "guard_image_id":image_id("goldbach-site-agent:site-check"),
            "lean_toolchain":(lean_dir/"lean-toolchain").read_text().strip(),
            "lean_binary_sha256":sha_file(toolchain/"bin/lean"), "lake_binary_sha256":sha_file(toolchain/"bin/lake"),
            "lake_manifest_sha256":sha_file(lean_dir/"lake-manifest.json"),
            "checklemma_sha256":sha_file(lean_dir/".lake/build/bin/checklemma"),
            "platform":output("docker","image","inspect","--format","{{.Os}}/{{.Architecture}}",verify_proof.IMAGE)}
    verified = repo/"verified-imports.json"
    if verified.exists():
        data["verified_imports_sha256"] = sha_file(verified)
    return data


def rpc(client, name, arguments):
    endpoint = "/connect/mcp" if client.base_url.host == "ai4s.dwknowledge.cloud" else "/mcp"
    response = client.post(endpoint,json={"jsonrpc":"2.0","id":1,"method":"tools/call",
                                      "params":{"name":name,"arguments":arguments}})
    response.raise_for_status()
    result = response.json()["result"]
    if result.get("isError"):
        raise ValueError(result["content"][0]["text"])
    data = result.get("structuredContent") or json.loads(result["content"][0]["text"])
    return data.get("result", data)


def fetch(client, url, destination, expected, bound):
    with client.stream("GET",url) as response, destination.open("xb") as stream:
        response.raise_for_status()
        digest = hashlib.sha256()
        length = 0
        for chunk in response.iter_bytes(1024*1024):
            length += len(chunk)
            if length>bound:
                raise ValueError("review_artifact_too_large")
            digest.update(chunk)
            stream.write(chunk)
    if not length or digest.hexdigest()!=expected:
        raise ValueError("review_artifact_hash_mismatch")


def rebuilt_certificate_digest(project, toolchain, work, module):
    """Export only from the freshly compiled leaf in the locked checker environment."""
    from verify_proof import IMAGE, PROOF_MODULE
    if not PROOF_MODULE.fullmatch(module):
        raise ValueError("invalid_registered_proof_module")
    compiled = work / "compiled"
    leaf = compiled.joinpath(*module.split(".")).with_suffix(".olean")
    if not leaf.is_file() or leaf.is_symlink():
        raise ValueError("missing_rebuilt_proof_object")
    lean_path = output(str(toolchain/"bin/lake"),"env","printenv","LEAN_PATH",cwd=project)
    lean_path = lean_path.replace(str(project), "/project")
    command = ["docker","run","--rm","--pull","never","--runtime","runsc","--network","none",
               "--read-only","--cap-drop","ALL","--security-opt","no-new-privileges","--pids-limit","128",
               "--memory","16g","--memory-swap","16g","--cpus","2","--user","1000:1000",
               "--ulimit","core=0:0","--ulimit","fsize=104857600:104857600",
               "--tmpfs","/tmp:rw,nosuid,nodev,noexec,size=128m",
               "--mount",f"type=bind,source={project},target=/project,readonly",
               "--mount",f"type=bind,source={compiled},target=/compiled,readonly",
               "--mount",f"type=bind,source={compiled/'Conjectures'},target=/project/.lake/build/lib/lean/Conjectures,readonly",
               "--mount",f"type=bind,source={toolchain},target=/toolchain,readonly",
               "--env","LEAN_PATH=/compiled:"+lean_path,"--env","LEAN_SYSROOT=/toolchain",
               "--entrypoint","/usr/bin/timeout",IMAGE,"--kill-after=10","120","/bin/sh","-ec",
               '/project/.lake/build/bin/checklemma --export-kproof "$1" /tmp/rebuilt.kproof >&2; '
               'sha256sum /tmp/rebuilt.kproof', "export",module]
    line = subprocess.check_output(command,text=True,timeout=160).strip()
    match = re.fullmatch(r"([a-f0-9]{64})  /tmp/rebuilt\.kproof",line)
    if not match:
        raise ValueError("invalid_export_checksum")
    return match[1]


def verify(repo, toolchain, bundle, work, mode, expected_export=None):
    from prepare_proof import ProofRefused, prepare_bundle
    from verify_proof import KProofWorker, ProofRejected, verify as verify_source

    try:
        file = prepare_bundle(bundle,repo,work)
        ownership_check = repo/".github/scripts/build-ownership.sh"
        if mode=="source":
            report = verify_source(file,work,repo/"lean",toolchain,ownership_check)
            if expected_export is not None:
                actual = rebuilt_certificate_digest(repo/"lean",toolchain,work,(work/"pr.module").read_text().strip())
                evidence = {"manifest":report,"rebuilt_kproof_sha256":actual}
                if actual != expected_export:
                    return "failed",{**evidence,"reason":"source_certificate_digest_mismatch"}
                return "passed",evidence
        else:
            worker = KProofWorker()
            try:
                report = worker.verify_kproof(file,work,repo/"lean",toolchain,ownership_check)
            finally:
                worker.close()
        return "passed",{"manifest":report}
    except ProofRefused as exc:
        return "failed",{"reason":str(exc)[:1000]}
    except ProofRejected as exc:
        reason = str(exc)[:1000]
        verdict = "execution_error" if reason.startswith(("REJECTED (timeout):","REJECTED (memory):")) else "failed"
        return verdict,{"reason":reason}
    except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as exc:
        return "execution_error",{"error_type":type(exc).__name__}


def one_review(client, private_key, repo, toolchain, measured, evidence_dir):
    request = rpc(client,"claim_lean_review",{"source_match": True})
    if request["state"]=="no_available_review":
        return request
    m = request["manifest"]
    assignment = str(uuid.UUID(m["assignment_id"]))
    prefix = f"/artifacts/reviews/{assignment}"
    base = request["environment"]
    if (m["protocol"] not in {"ai4s-lean-review-v1","ai4s-lean-review-v2"} or m["mode"] not in {"source","certificate"}
            or m["verifier_sha256"]!=hashlib.sha256(encoded(measured)).hexdigest()
            or any(measured[key]!=base[key] for key in ("source_revision","proof_image","platform",
                   "lean_toolchain","lean_binary_sha256","lake_manifest_sha256"))
            or hashlib.sha256(request["statement"].encode()).hexdigest()!=m["statement_sha256"]):
        raise ValueError("assigned_review_does_not_match_the_enrolled_environment")
    with tempfile.TemporaryDirectory(prefix="ai4s-lean-review-") as directory:
        root = Path(directory)
        bundle, work = root/"bundle", root/"work"
        bundle.mkdir()
        work.mkdir()
        fetch(client,prefix+"/source",bundle/"proof.lean",m["source_sha256"],2*1024*1024)
        if m["mode"]=="certificate":
            bound = request.get("web_certificate_size") or 100*1024**2
            if type(bound) is not int or not 0<bound<=512*1024**2:
                raise ValueError("invalid_certificate_size")
            fetch(client,prefix+"/kproof",bundle/"proof.kproof",m["kproof_sha256"],bound)
        bound_source = m["protocol"]=="ai4s-lean-review-v2"
        if bound_source and (m["mode"]!="source" or not re.fullmatch(r"[a-f0-9]{64}",m.get("kproof_sha256") or "")):
            raise ValueError("invalid_source_certificate_assignment")
        ticket = {"file":m["file"], "module":m["module"], "kind":m["kind"], "gap":m["task_id"],
                  "statement_sha256":m["statement_sha256"],"source_sha256":m["source_sha256"],
                  "kproof_sha256":m["kproof_sha256"] if m["mode"]=="certificate" else None}
        if isinstance(request.get("imports"),list):
            ticket.update(statement=request["statement"],imports=request["imports"])
        (bundle/"ticket.json").write_bytes(encoded(ticket))
        verdict, report = verify(repo,toolchain,bundle,work,m["mode"],m["kproof_sha256"] if bound_source else None)
        report_bytes = encoded(report)
        digest = hashlib.sha256(report_bytes).hexdigest()
        extra = {"rebuilt_kproof_sha256":report.get("rebuilt_kproof_sha256","")} if bound_source else {}
        signature = private_key.sign(encoded({**m,**extra,"verdict":verdict,"evidence_sha256":digest})).hex()
        if evidence_dir:
            fd = os.open(evidence_dir/(assignment+".json"),os.O_WRONLY|os.O_CREAT|os.O_TRUNC,0o600)
            with os.fdopen(fd,"wb") as evidence:
                evidence.write(encoded({"receipt":m,"verdict":verdict,"report":report,"signature":signature}))
        return rpc(client,"record_lean_review",{"assignment_id":assignment,"verdict":verdict,
                                               "evidence_sha256":digest,"signature":signature,**extra})


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("action",choices=("profile","once"))
    parser.add_argument("--repo",required=True,type=Path)
    parser.add_argument("--toolchain",required=True,type=Path)
    parser.add_argument("--private-key",required=True,type=Path)
    parser.add_argument("--evidence-dir",type=Path)
    parser.add_argument("--base-url",default="http://127.0.0.1:18765")
    args = parser.parse_args()
    repo, toolchain = args.repo.resolve(),args.toolchain.resolve()
    private_key = serialization.load_pem_private_key(args.private_key.read_bytes(),password=None)
    if not isinstance(private_key,Ed25519PrivateKey) or args.private_key.stat().st_mode & 0o077:
        raise ValueError("private_ed25519_key_with_owner_only_permissions_required")
    measured = profile(repo,toolchain)
    if args.action=="profile":
        print(json.dumps({"verifier_sha256":hashlib.sha256(encoded(measured)).hexdigest(),
                          "public_key":private_key.public_key().public_bytes_raw().hex(), "observed":measured}))
        return
    parsed = urlsplit(args.base_url)
    if parsed.scheme!="https" and not (parsed.scheme=="http" and parsed.hostname in {"127.0.0.1","localhost","::1"}):
        raise ValueError("https_or_local_tunnel_required")
    token = os.environ.pop("AI4S_REVIEW_BINDING_TOKEN")
    headers = {"Authorization":f"Bearer {token}","Accept":"application/json, text/event-stream"}
    with httpx.Client(base_url=args.base_url,headers=headers,timeout=120,follow_redirects=False,trust_env=False) as client:
        print(json.dumps(one_review(client,private_key,repo,toolchain,measured,args.evidence_dir)))


if __name__=="__main__":
    main()
