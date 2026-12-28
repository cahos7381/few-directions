"""Build, audit public theorem dependencies and replay in a fresh Lean kernel.

Usage from any directory:
    python scripts/verify.py --cache
    python scripts/verify.py
    python scripts/verify_export.py

Only the first invocation on a new checkout needs --cache. The second
script replays a targeted export with six checker configurations.
"""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess

ROOT = Path(__file__).resolve().parents[1]
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
REQUIRED = {
    "Directions.jamison_literal",
    "Directions.jamison_explicit",
    "Directions.jamison_sharp_rigidity",
    "Directions.jamison_sharp_threshold",
    "Directions.jamison_uniform_classification",
    "Directions.jamison_uniform_chief",
    "Directions.jamison_classification_1502",
    "Directions.jamison_lossless_classification",
    "Directions.jamison_lossless_forms",
    "Directions.jamison_lossless_counts",
    "Directions.jamison_lossless_distances",
}
TARGETS_SHA256 = "7486cabb943ffb572422be6ba480e812cd12033a9ad6cc7c80698390896c0035"


def run(*args, capture=False):
    print("+", " ".join(map(str, args)), flush=True)
    proc = subprocess.run(
        args, cwd=ROOT, check=False,
        stdout=subprocess.PIPE if capture else None,
        stderr=subprocess.STDOUT if capture else None, encoding="utf-8",
    )
    if proc.returncode:
        if capture:
            print(proc.stdout)
        raise SystemExit(f"Command failed with exit code {proc.returncode}.")
    return proc.stdout


def audit(output):
    checks = (ROOT / "Check.lean").read_text(encoding="utf-8")
    targets = set(re.findall(r"^#print axioms (\S+)", checks, flags=re.M))
    digest = hashlib.sha256(("\n".join(sorted(targets))+"\n").encode("utf-8")).hexdigest()
    if digest != TARGETS_SHA256:
        raise SystemExit("The audit list differs from the published set of 7,323 targets.")
    absent = REQUIRED - targets
    if absent:
        raise SystemExit(f"Missing checks for {sorted(absent)}")
    found = {}
    pattern = r"'(\S+)' depends on axioms:\s*\[([^\]]*)\]"
    for name, axioms in re.findall(pattern, output):
        found[name] = {a.strip() for a in axioms.split(",") if a.strip()}
    for name in re.findall(r"'(\S+)' does not depend on any axioms", output):
        found[name] = set()
    missing = targets - set(found)
    if missing:
        print(output)
        raise SystemExit(f"No result for {sorted(missing)}")
    for name in sorted(targets):
        extra = found[name] - STANDARD
        if extra:
            raise SystemExit(f"Unexpected axioms in {name}: {sorted(extra)}")
    print(f"{len(targets)} dependency checks passed. Allowed axioms: {sorted(STANDARD)}")


def inspect_sources():
    digest = hashlib.sha256()
    # Sort path components identically on Windows, macOS and Linux.
    files = sorted(
        (ROOT / "Directions").rglob("*.lean"),
        key=lambda p: tuple(part.casefold() for part in p.relative_to(ROOT).parts),
    ) + [
        ROOT / name for name in ("Directions.lean", "Check.lean", "lean-toolchain",
                                 "lakefile.toml", "lake-manifest.json")]
    imports = set()
    for path in files:
        text = path.read_text(encoding="utf-8-sig")
        rel = path.relative_to(ROOT).as_posix()
        digest.update(rel.encode() + b"\0" + text.encode() + b"\0")
        if path.suffix != ".lean":
            continue
        imports.update(re.findall(r"^.*?\bimport\s+(Mathlib\.\S+)", text, flags=re.M))
        if re.search(r"\b(sorry|admit|native_decide|sorryAx|unsafe|axiom|implemented_by)\b", text):
            raise SystemExit(f"Review a flagged token in {rel}.")
    print(f"{len(files)-3} Lean files, source and lockfile SHA-256 {digest.hexdigest()}")
    return sorted(imports)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", action="store_true", help="fetch needed Mathlib objects")
    parser.add_argument("--quick", action="store_true", help="omit the fresh kernel replay")
    args = parser.parse_args()
    if not shutil.which("lake"):
        raise SystemExit("lake not found. Install elan and add its bin directory to PATH.")
    imports = inspect_sources()
    os.environ.setdefault("LEAN_NUM_THREADS", "6")
    run("lake", "env", "lean", "--version")
    if args.cache:
        run("lake", "exe", "cache", "get", *imports)
    run("lake", "build")
    audit(run("lake", "env", "lean", "Check.lean", capture=True))
    if not args.quick:
        run("lake", "env", "leanchecker", "--fresh", "-v", "Directions")
        print("Fresh Lean kernel replay passed.")
    print("All requested checks passed.")


if __name__ == "__main__":
    main()
