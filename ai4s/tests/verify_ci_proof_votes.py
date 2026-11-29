"""Opt-in closed-loop proof cases using a local pinned Linux CheckLemma daemon and test identities."""
import asyncio
import hashlib
import os
import subprocess

import lean_review
from verify_ci_https import website_round_trip

MODULE = "Conjectures.AI4STest.Proof"
FILE = "lean/Conjectures/AI4STest/Proof.lean"
SOURCE = b"theorem Conjectures.AI4STest.Proof : 1 + 1 = 2 := rfl\n"
COMPILE = '''
set -eu
ulimit -Sn 65536
export LEAN_NUM_THREADS=2
build=$(mktemp -d /tmp/ai4s-member.XXXXXXXX)
trap 'rm -r -- "$build"' EXIT
mkdir -p "$build/Conjectures/AI4STest"
cd "$build"
toolchain=/toolchain
if [ -x /tmp/toolchain-local/bin/lean ]; then
    toolchain=/tmp/toolchain-local
fi
cp /case/CheckLemma.lean CheckLemma.lean
cat > Conjectures/AI4STest/Proof.lean
export LEAN_PATH="$build:/case" LEAN_SYSROOT="$toolchain"
"$toolchain/bin/lean" -o Conjectures/AI4STest/Proof.olean Conjectures/AI4STest/Proof.lean >&2
"$toolchain/bin/lean" --run CheckLemma.lean --export-kproof Conjectures.AI4STest.Proof "$build/member-export.kproof" >&2
cat "$build/member-export.kproof"
'''
CHECK = '''
set -eu
cat > /tmp/member-leaf.kproof
printf '%s' "$1" >/tmp/member-statement
until grep -qx READY /tmp/check-out; do sleep 1; done
start=$(wc -l </tmp/check-out)
printf 'Conjectures.AI4STest.Proof\\t/tmp/member-statement\\tcheck\\t/tmp/member-leaf.kproof\\n' >/tmp/check-in
while :; do
  if tail -n "+$((start+1))" /tmp/check-out | grep -qx END_RESULT; then
    tail -n "+$((start+1))" /tmp/check-out
    exit 0
  fi
  sleep 0.2
done
'''


def kernel(container, script, data, *args):
    result=subprocess.run(["docker","exec","-i",container,"/bin/sh","-c",script,"fixture",*args],input=data,
                          stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=1100)
    if result.returncode:
        raise AssertionError(result.stderr.decode(errors="replace")[-600:])
    return result.stdout


async def exercise(app,checkout,keyfile,client,tool,headers,keys,enroll,src,cert,third,environment):
    container=os.environ["AI4S_TEST_KERNEL_CONTAINER"]
    exporter = os.getenv("AI4S_TEST_EXPORT_CONTAINER", container)
    certificate=await asyncio.to_thread(kernel,exporter,COMPILE,SOURCE)
    assert certificate.startswith(b"KPRF")
    await enroll(third,"third-certificate","certificate")
    for case,statement in enumerate(("1 + 1 = 2","2 + 2 = 4")):
        job={"submission_id":("8" if case==0 else "9")*40,"desk":"goldbach","kind":"prove",
             "task_id":f"L-web-kernel-{case}","module":MODULE,"file":FILE,"imports":[],"statement":statement,
             "contributor_uid":7010,"contributor_handle":"fixture","environment_sha256":environment,
             "statement_sha256":hashlib.sha256(statement.encode()).hexdigest(),"source_sha256":hashlib.sha256(SOURCE).hexdigest(),
             "kproof_sha256":hashlib.sha256(certificate).hexdigest()}
        outcomes=[]
        async def cast_vote(index):
            member=(src,cert,third)[index]
            work=await tool("claim_lean_review",{"source_match":True},member)
            manifest=work["manifest"]
            assert manifest["module"]==MODULE and work["statement"]==statement
            downloaded=(await client.get(work["source_download"],headers=headers(member))).content
            assert downloaded==SOURCE and hashlib.sha256(downloaded).hexdigest()==manifest["source_sha256"]
            if manifest["mode"]=="source":
                leaf=await asyncio.to_thread(kernel,exporter,COMPILE,downloaded)
            else:
                leaf=(await client.get(work["kproof_download"],headers=headers(member))).content
            assert hashlib.sha256(leaf).hexdigest()==manifest["kproof_sha256"]
            log=await asyncio.to_thread(kernel,container,CHECK,leaf,work["statement"])
            exitcode=int(log.splitlines()[0].split()[1])
            assert exitcode==case and (b"ACCEPTED" if case==0 else b"REJECTED (statement)") in log,log
            verdict="passed" if exitcode==0 else "failed"
            evidence=hashlib.sha256(log).hexdigest()
            extra={"rebuilt_kproof_sha256":hashlib.sha256(leaf).hexdigest() if not exitcode else ""} if index==0 else {}
            receipt={**manifest,"verdict":verdict,"evidence_sha256":evidence,**extra}
            signature=keys[member["user_id"]].sign(lean_review.canonical_receipt(receipt)).hex()
            await tool("record_lean_review",{"assignment_id":manifest["assignment_id"],"signature":signature,
                                            "verdict":verdict,"evidence_sha256":evidence,**extra},member)
            outcomes.append(exitcode)
        await website_round_trip(app,checkout,keyfile,job,SOURCE,certificate,cast_vote,accept=(case==0))
        assert outcomes==[case]*3
        print("PASS signed Linux CheckLemma votes",outcomes,"->","released" if case==0 else "held",flush=True)
