"""Compare a local Goldbach checkout with the pinned AI4S repository reference."""

import argparse
import hashlib
import json
import subprocess
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path)
    args = parser.parse_args()
    reference = json.loads(Path(__file__).with_name("goldbach_environment.json").read_text())
    root = args.checkout.resolve(strict=True)
    git = subprocess.run(["git", "-C", str(root), "rev-parse", "HEAD"], capture_output=True, text=True, timeout=10)
    revision = git.stdout.strip() if git.returncode == 0 else None
    mismatches = []
    for name, expected in reference["files_sha256"].items():
        file = root / name
        if not file.is_file() or not file.resolve().is_relative_to(root):
            mismatches.append(name)
            continue
        if hashlib.sha256(file.read_bytes()).hexdigest() != expected:
            mismatches.append(name)
    matches = revision == reference["revision"] and not mismatches
    print(json.dumps({"repository_matches": matches, "expected_revision": reference["revision"],
                      "current_revision": revision, "changed_or_missing_files": mismatches,
                      "authority": reference["authority"], "ci_attestation": None}, ensure_ascii=False))
    return 0 if matches else 1


if __name__ == "__main__":
    raise SystemExit(main())
