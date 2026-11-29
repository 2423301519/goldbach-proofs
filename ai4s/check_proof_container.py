"""Measure a Goldbach Lean environment and produce arguments for compare_environment."""

import argparse
import hashlib
import json
import os
import platform as runtime_platform
import re
import subprocess
import sys
import tempfile
from pathlib import Path


FILES = Path(__file__).resolve().parent


def run(*args, **kwargs):
    result = subprocess.run(args, capture_output=True, text=True, timeout=180, **kwargs)
    if result.returncode:
        raise ValueError(f"{args[0]} exited with {result.returncode}: {result.stderr.strip() or result.stdout.strip()}")
    return result.stdout


def digest(path):
    with path.open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


def git_head(directory):
    return run("git", "-c", f"safe.directory={directory}", "-C", str(directory), "rev-parse", "HEAD").strip()


def pinned_git_environment(manifest, checkout):
    """Allow Git to read the fixed checkout and its pinned Lake packages."""
    packages = json.loads(manifest.read_text())["packages"]
    directories = [checkout]
    for package in packages:
        name = package["name"]
        if re.fullmatch(r"[A-Za-z0-9_-]+", name):
            directories.append(checkout / "lean" / ".lake" / "packages" / name)
    config = {"GIT_CONFIG_COUNT": str(len(directories))}
    for index, directory in enumerate(directories):
        config[f"GIT_CONFIG_KEY_{index}"] = "safe.directory"
        config[f"GIT_CONFIG_VALUE_{index}"] = str(directory)
    return config


def pinned_git_config(manifest):
    return [part for key, value in pinned_git_environment(manifest, Path("/project")).items()
            for part in ("-e", f"{key}={value}")]


def current_platform():
    machine = runtime_platform.machine().lower()
    architecture = {"x86_64": "amd64", "aarch64": "arm64"}.get(machine, machine)
    return f"{runtime_platform.system().lower()}/{architecture}"


def toolchain_environment(toolchain):
    return {**os.environ, "LEAN_SYSROOT": str(toolchain),
            "PATH": str(toolchain / "bin") + os.pathsep + os.environ.get("PATH", os.defpath)}


def workspace_measurements(checkout, toolchain, profile):
    lean_dir = checkout / "lean"
    manifest_sha256 = digest(lean_dir / "lake-manifest.json")
    if manifest_sha256 != profile["expected"]["lake_manifest_sha256"]:
        raise ValueError("The workspace Lake lock file is different.")
    mathlib = lean_dir / ".lake" / "packages" / "mathlib"
    if not (mathlib / ".git").exists():
        raise ValueError("Mathlib is missing. Prepare Goldbach's pinned dependencies and cache first.")
    return {
        "lean_toolchain": (lean_dir / "lean-toolchain").read_text().strip(),
        "lean_binary_sha256": digest(toolchain / "bin" / "lean"),
        "lake_binary_sha256": digest(toolchain / "bin" / "lake"),
        "lake_manifest_sha256": manifest_sha256,
        "mathlib_revision": git_head(mathlib),
        "checkout_revision": git_head(checkout),
    }


def inspect_current_container(checkout, toolchain, profile):
    platform = current_platform()
    if platform != profile["expected"]["platform"]:
        raise ValueError(f"Current environment is {platform}; this Lean baseline requires {profile['expected']['platform']}.")
    measured = workspace_measurements(checkout, toolchain, profile)
    env = toolchain_environment(toolchain)
    versions = {program + "_version": run(str(toolchain / "bin" / program), "--version", env=env).strip()
                for program in ("lean", "lake")}
    return {"platform": platform, **measured}, versions


def inspect(checkout, toolchain, profile):
    target = profile["expected"]["image"]
    platform = profile["expected"]["platform"]
    image = json.loads(run("docker", "image", "inspect", target))[0]
    if f'{image.get("Os", "")}/{image.get("Architecture", "")}' != platform:
        image = json.loads(run("docker", "image", "inspect", "--platform", platform, target))[0]
    measured = workspace_measurements(checkout, toolchain, profile)

    with tempfile.TemporaryDirectory(prefix=".ai4s-lean-check-", dir=checkout.parent) as directory:
        probe = Path(directory)
        probe.chmod(0o755)
        (probe / "Example.lean").write_text("theorem ai4sProbe : 2 + 2 = 4 := by decide\n")
        (probe / "Rejected.lean").write_text("theorem ai4sRejectedProbe : True := Nat.zero\n")
        owner = checkout.stat()
        container_user = f"{owner.st_uid}:{owner.st_gid}" if owner.st_uid else "65534:65534"
        container = (
            "docker", "run", "--rm", "--pull", "never", "--platform", platform,
            "--read-only", "--cap-drop", "ALL",
            "--security-opt", "no-new-privileges", "--user", container_user,
            "--mount", f"type=bind,src={toolchain},dst=/toolchain,readonly",
            "--mount", f"type=bind,src={probe},dst=/probe,readonly",
            "--tmpfs", "/tmp:rw,nosuid,nodev,size=128m", "-e", "HOME=/tmp", "-e", "LEAN_SYSROOT=/toolchain",
        )
        lean = (*container, "--entrypoint", "/toolchain/bin/lean", target)
        version = run(*lean, "--version").strip()
        run(*lean, "/probe/Example.lean")
        rejected = subprocess.run((*lean, "/probe/Rejected.lean"), capture_output=True, text=True, timeout=180)
        diagnostic = (rejected.stdout + rejected.stderr).strip()
        if rejected.returncode != 1 or "type mismatch" not in diagnostic.lower():
            raise ValueError(f"The intentionally invalid proof returned {rejected.returncode} instead of the "
                             f"expected Lean type mismatch (exit 1). {diagnostic}")
        print("Proof cases passed. Valid proof exited 0. Invalid proof exited 1 with the expected type mismatch.",
              file=sys.stderr)

    return {
        "platform": f'{image["Os"]}/{image["Architecture"]}',
        "image": target,
        # The pin is an OCI index digest. Docker's local ID can instead be the image config hash.
        "image_id": next((ref.split("@", 1)[1] for ref in image.get("RepoDigests", []) if ref == target), ""),
        **measured,
        "root_filesystem": "read_only",
    }, version


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path)
    parser.add_argument("toolchain", type=Path)
    parser.add_argument("--current-container", action="store_true",
                        help="Check versions and hashes in the current Linux container without running Docker.")
    args = parser.parse_args()
    profile = json.loads((FILES / "goldbach_container_profile.json").read_text())
    repository = json.loads((FILES / "goldbach_environment.json").read_text())
    checkout = args.checkout.resolve(strict=True)
    toolchain = args.toolchain.resolve(strict=True)
    try:
        if args.current_container:
            observed, versions = inspect_current_container(checkout, toolchain, profile)
            smoke = {"state": "not_required"}
        else:
            observed, lean_version = inspect(checkout, toolchain, profile)
            versions = {"lean_version": lean_version}
            smoke = {"state": "passed", "valid_exit_code": 0, "invalid_exit_code": 1,
                     "invalid_diagnostic": "type mismatch"}
    except (OSError, ValueError, subprocess.SubprocessError) as exc:
        parser.exit(1, f"AI4S environment check stopped: {exc}\n")
    omitted = profile["current_container_optional_fields"] if args.current_container else ()
    mismatches = [key for key, expected in profile["expected"].items()
                  if key not in omitted and observed.get(key) != expected]
    changed_files = []
    for name, expected in repository["files_sha256"].items():
        path = checkout / name
        measured = digest(path) if path.is_file() and path.resolve().is_relative_to(checkout) else None
        if measured is not None:
            observed[f"file:{name}"] = measured
        if measured != expected:
            changed_files.append(name)
    result = {"profile_id": profile["id"], "observed": observed, **versions,
              "proof_smoke_tests": smoke, "local_probe_passed": True, "mismatches": mismatches,
              "changed_reference_files": changed_files}
    if args.current_container:
        result["environment_mode"] = "current_container"
    print(json.dumps(result, ensure_ascii=False))
    return 1 if mismatches or changed_files else 0


if __name__ == "__main__":
    raise SystemExit(main())
