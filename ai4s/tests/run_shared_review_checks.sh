#!/usr/bin/env bash
# Isolated regressions for both AI4S and the matching CI candidate checkout.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd -P)
ci=$(cd "${1:?pass the matching Goldbach CI checkout}" && pwd -P)
scratch=$(mktemp -d)
scratch=$(cd "$scratch" && pwd -P)
kernel=
postgres_started=0
cleanup() {
    if [[ -n $kernel ]]; then docker stop -t 1 "$kernel" >/dev/null 2>&1 || true; fi
    if [[ $postgres_started == 1 ]]; then pg_ctl -D "$scratch/pg" stop -m fast >/dev/null; fi
    rm -r -- "$scratch"
}
trap cleanup EXIT
export TMPDIR="$scratch" PGHOST="$scratch" PGPORT=55718 AI4S_TEST_CI_CHECKOUT="$ci"
unset PGDATABASE PGUSER PGOPTIONS AI4S_TEST_KERNEL_CONTAINER
initdb -D "$scratch/pg" -A trust --no-locale -E UTF8 >/dev/null
pg_ctl -D "$scratch/pg" -l "$scratch/pg.log" -o "-k '$scratch' -p $PGPORT -c listen_addresses=''" start >/dev/null
postgres_started=1
createdb mathmcp
cd "$repo"

# Set both paths to use the real kernel. Inputs and Docker image are already local.
if [[ -n ${AI4S_TEST_LEAN_PROJECT:-} || -n ${AI4S_TEST_LEAN_TOOLCHAIN:-} ]]; then
    project=$(cd "${AI4S_TEST_LEAN_PROJECT:?missing Lean checkout}/lean" && pwd -P)
    toolchain=$(cd "${AI4S_TEST_LEAN_TOOLCHAIN:?missing Linux Lean toolchain}" && pwd -P)
    [[ -f $project/CheckLemma.lean && -f $project/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]
    image=$(python3 -c 'import json; print(json.load(open("goldbach_container_profile.json"))["expected"]["image"])')
    kernel=$(docker run -d --rm --pull never --platform linux/amd64 --network none --cap-drop ALL \
        --security-opt no-new-privileges --read-only --user 1000:1000 --cpus 2 \
        --memory 6656m --memory-swap 6656m --ulimit nofile=65536:65536 --tmpfs /tmp:rw,size=128m \
        -v "$project:/case:ro" -v "$toolchain:/toolchain:ro" -w /tmp --entrypoint /bin/sh "$image" -ec '
        export LEAN_NUM_THREADS=2 PATH=/toolchain/bin:$PATH LEAN_PATH=/tmp/test-meta:/case/.lake/build/lib/lean
        for lib in /case/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$lib"; done
        mkdir -p /tmp/test-meta/ResearchSupport
        cd /tmp/test-meta
        cp /case/ResearchSupport/Defs.lean ResearchSupport/Defs.lean
        lean -o ResearchSupport/Defs.olean ResearchSupport/Defs.lean
        mkfifo /tmp/check-in && touch /tmp/check-out
        exec 3<>/tmp/check-in
        exec /usr/bin/timeout 1200 lean --run /case/CheckLemma.lean --serve-kproof <&3 >/tmp/check-out')
    export AI4S_TEST_KERNEL_CONTAINER="$kernel"
fi

uv run --with-requirements requirements.in --with cryptography -- python -u tests/verify_lean_review.py
uv run --with-requirements requirements.in --with cryptography -- python -u tests/verify_goldbach_bridge.py
cd "$ci"
PYTHONPATH=.:deploy:deploy/jenkins uv run --with Pillow -- python -m unittest \
    deploy.jenkins.test_private_pipeline deploy.test_confidential_submit \
    deploy.test_desk_scale.DeskScaleTest.test_agent_attribution_across_problem_desks \
    deploy.test_desk_scale.DeskScaleTest.test_ai4s_published_proof_settles_across_desks_and_replays_once
