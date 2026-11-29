"""Download the pinned public Goldbach environment directly to a local workspace."""

import argparse
import json
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

from check_proof_container import (FILES, current_platform, digest, git_head, pinned_git_config,
                                   pinned_git_environment, toolchain_environment)


def run(*args, **kwargs):
    subprocess.run(args, check=True, **kwargs)


def preflight(root, profile, current_container=False):
    commands = ("git", "curl", "zstd", "tar") if current_container else ("docker", "git", "curl", "zstd", "tar")
    missing = [name for name in commands if not shutil.which(name)]
    if missing:
        raise ValueError("Missing commands: " + ", ".join(missing) + ". See get_environment_setup for installation.")
    required = profile["expected"]["platform"]
    if current_container:
        host = current_platform()
        if host != required:
            raise ValueError(f"Current environment is {host}; this Lean baseline requires {required}.")
        runtime = {"environment_mode": "current_container", "platform": host}
    else:
        daemon = subprocess.run(("docker", "info", "--format", "{{.OSType}}/{{.Architecture}}"),
                                capture_output=True, text=True, timeout=20)
        if daemon.returncode:
            raise ValueError("Docker cannot connect to its runtime. Start Docker Desktop or Colima on macOS, "
                             "or start Docker Engine and check socket access on Linux.\n" + daemon.stderr.strip())
        if not daemon.stdout.strip().startswith("linux/"):
            raise ValueError("Docker must be running Linux containers.")
        runtime = {"docker_runtime": daemon.stdout.strip()}
    root.mkdir(parents=True, exist_ok=True)
    return {**runtime, "workspace": str(root), "free_gib": round(shutil.disk_usage(root).free / 2**30, 1),
            "required_platform": required}


def prepare(root, profile, checkout=None, toolchain=None, use_lean_mirror=False, current_container=False):
    expected = profile["expected"]
    downloads = profile["downloads"]
    image = expected["image"]
    checkout = checkout or root / "goldbach-proofs"
    toolchain = toolchain or root / "toolchain"
    if not current_container:
        local_image = subprocess.run(("docker", "image", "inspect", "--platform", expected["platform"], image),
                                     capture_output=True)
        if local_image.returncode:
            run("docker", "pull", "--platform", expected["platform"], image)
        run("docker", "run", "--rm", "--pull", "never", "--platform", expected["platform"],
            "--read-only", "--cap-drop", "ALL", "--security-opt", "no-new-privileges",
            "--entrypoint", "/bin/uname", image, "-m")
    if not (checkout / ".git").exists():
        checkout.mkdir(exist_ok=True)
        if any(checkout.iterdir()):
            raise ValueError("Choose a workspace with an empty goldbach-proofs directory.")
        run("git", "-C", str(checkout), "init", "-q")
    head = subprocess.run(("git", "-C", str(checkout), "rev-parse", "--verify", "HEAD"),
                          capture_output=True, text=True)
    if head.returncode != 0:
        run("git", "-C", str(checkout), "fetch", "--depth", "1", downloads["repository"], expected["checkout_revision"])
        run("git", "-C", str(checkout), "checkout", "--detach", expected["checkout_revision"])
    if git_head(checkout) != expected["checkout_revision"]:
        raise ValueError("The workspace checkout is at a different revision.")
    manifest = checkout / "lean" / "lake-manifest.json"
    if digest(manifest) != expected["lake_manifest_sha256"]:
        raise ValueError("The workspace Lake lock file is different.")

    archive = root / "lean-linux-amd64.tar.zst"
    partial = archive.with_suffix(".partial")
    if not (toolchain / "bin" / "lean").exists():
        if not archive.exists():
            if not partial.exists() or digest(partial) != downloads["toolchain_archive_sha256"]:
                toolchain_url = downloads["toolchain_mirror_url" if use_lean_mirror else "toolchain_url"]
                run("curl", "--fail", "--show-error", "--location", "--retry", "2",
                    "--continue-at", "-", "--output", str(partial), toolchain_url)
            if digest(partial) != downloads["toolchain_archive_sha256"]:
                raise ValueError("Lean archive checksum mismatch.")
            partial.replace(archive)
        if digest(archive) != downloads["toolchain_archive_sha256"]:
            raise ValueError("Lean archive checksum mismatch.")
        with tempfile.TemporaryDirectory(prefix=".toolchain-", dir=root) as stage:
            extracted = Path(stage) / "toolchain"
            extracted.mkdir()
            with subprocess.Popen(("zstd", "-dc", str(archive)), stdout=subprocess.PIPE) as decompressor:
                try:
                    subprocess.run(("tar", "-xf", "-", "-C", str(extracted), "--strip-components", "1"),
                                   stdin=decompressor.stdout, check=True)
                finally:
                    decompressor.stdout.close()
                if decompressor.wait() != 0:
                    raise ValueError("Lean archive decompression failed.")
            for program in ("lean", "lake"):
                if digest(extracted / "bin" / program) != expected[f"{program}_binary_sha256"]:
                    raise ValueError(f"{program} binary checksum mismatch.")
            extracted.rename(toolchain)
    for program in ("lean", "lake"):
        if digest(toolchain / "bin" / program) != expected[f"{program}_binary_sha256"]:
            raise ValueError(f"{program} binary checksum mismatch.")

    cache_home = root / "cache-home"
    cache_home.mkdir(exist_ok=True)
    if current_container:
        env = {**toolchain_environment(toolchain), **pinned_git_environment(manifest, checkout),
               "HOME": str(cache_home)}
        run(str(toolchain / "bin" / "lake"), "exe", "cache", "get", cwd=checkout / "lean", env=env)
    else:
        run("docker", "run", "--rm", "--pull", "never", "--platform", "linux/amd64",
            "--user", f"{os.getuid()}:{os.getgid()}", "--cap-drop", "ALL",
            "--security-opt", "no-new-privileges", "--read-only",
            "--tmpfs", "/tmp:rw,nosuid,nodev,size=512m",
            "--mount", f"type=bind,src={checkout},dst=/project",
            "--mount", f"type=bind,src={toolchain},dst=/toolchain,readonly",
            "--mount", f"type=bind,src={cache_home},dst=/cache-home",
            "-e", "HOME=/cache-home", "-e", "LEAN_SYSROOT=/toolchain",
            *pinned_git_config(manifest),
            "-e", "PATH=/toolchain/bin:/usr/local/bin:/usr/bin:/bin", "--workdir", "/project/lean",
            "--entrypoint", "/toolchain/bin/lake", image, "exe", "cache", "get")
    return checkout, toolchain


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("workspace", type=Path)
    parser.add_argument("--preflight", action="store_true", help="Check prerequisites without downloading images or Lean.")
    parser.add_argument("--current-container", action="store_true",
                        help="Prepare inside the current Linux container without Docker.")
    parser.add_argument("--checkout", type=Path, help="Reuse an existing Goldbach checkout at the pinned revision.")
    parser.add_argument("--toolchain", type=Path, help="Reuse an existing unpacked Linux amd64 Lean toolchain.")
    parser.add_argument("--lean-mirror", action="store_true", help="Download Lean from the pinned SJTUG mirror URL.")
    args = parser.parse_args()
    profile = json.loads((FILES / "goldbach_container_profile.json").read_text())
    root = args.workspace.resolve()
    try:
        checks = preflight(root, profile, args.current_container)
        if args.preflight:
            print(json.dumps(checks, ensure_ascii=False))
            return
        checkout = args.checkout.resolve(strict=True) if args.checkout else None
        toolchain = args.toolchain.resolve(strict=True) if args.toolchain else None
        checkout, toolchain = prepare(root, profile, checkout, toolchain, use_lean_mirror=args.lean_mirror)
    except (OSError, ValueError, subprocess.SubprocessError) as exc:
        parser.exit(1, f"AI4S environment setup stopped: {exc}\n")
    print(json.dumps({"checkout": str(checkout), "toolchain": str(toolchain)}, ensure_ascii=False))


if __name__ == "__main__":
    main()
