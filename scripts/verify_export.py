"""Replay a targeted proof export with the kernels shipped in Lean 4.37.1.

Run from the project root after scripts/verify.py. For a smoke test use
    python scripts/verify_export.py --only Directions.jamison_explicit
The default is every theorem listed under '#print axioms' in Check.lean.
This is a direct, local cross-check on our own sources. For untrusted
third-party projects use Lake's isolated checking on a supported Linux host.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory
from time import monotonic

from verify import ROOT, STANDARD, audit, inspect_sources, run

KERNELS = {
    "leanchecker": ["--silent", "--from-export"],
    "leanchecker-paranoid": ["--silent", "--from-export"],
    "lean4lean": ["--import"],
    "nanoda_bin": [],
    "con-leche": [],
    "con-ron": [],
}


def replay(directory, kernels, targets):
    path = directory / "proof.ndjson"
    config = directory / "nanoda.json"
    env = os.environ.copy()
    env["LEAN_ABORT_ON_PANIC"] = "1"
    bindir = Path(run("lean", "--print-prefix", capture=True).strip()) / "bin"
    names = ["leanexport", *kernels]
    programs = {k: shutil.which(k, path=str(bindir)) for k in names}
    absent = [k for k in names if not programs[k]]
    if absent:
        raise SystemExit(f"Missing executables in {bindir}: {absent}")
    print(f"Exporting {len(targets)} declarations and their dependencies", flush=True)
    command = ["lake", "env", programs["leanexport"], "Directions", "--", *targets]
    # Leave room for Lake's environment wrapper on Windows. The file reader
    # checks every name and calls the same LeanExport.dumpEnv in the same order.
    if len(subprocess.list2cmdline(command).encode("utf-16-le")) > 56000:
        listing = directory / "targets.txt"
        listing.write_text("\n".join(targets) + "\n", encoding="utf-8")
        command = ["lake", "env", "lean", "--run", "scripts/ExportList.lean", str(listing)]
        print("Reading the export list from a file", flush=True)
    with path.open("wb") as dest:
        subprocess.run(command, cwd=ROOT, env=env, stdout=dest, check=True)
    digest = hashlib.sha256()
    with path.open("rb") as f:
        header = json.loads(f.readline())
        if "meta" not in header:
            raise ValueError(f"Unexpected export header: {header}")
        print(header, flush=True)
        f.seek(0)
        for block in iter(lambda: f.read(1024 * 1024), b""):
            digest.update(block)
    if path.stat().st_size < 1024:
        raise ValueError("Truncated or empty export")
    print(f"Export {path.stat().st_size:,} bytes, SHA-256 {digest.hexdigest()}", flush=True)
    config.write_text(json.dumps({
        "use_stdin": False, "export_file_path": str(path),
        "permitted_axioms": sorted(STANDARD), "unpermitted_axiom_hard_error": True,
        "num_threads": 4, "nat_extension": True, "string_extension": True,
    }), encoding="utf-8")
    failures = []
    for kernel in kernels:
        start = monotonic()
        print(f"Running {kernel}", flush=True)
        target = config if kernel == "nanoda_bin" else path
        proc = subprocess.run([programs[kernel], *KERNELS[kernel], target], cwd=directory,
                              env=env, check=False)
        seconds = monotonic() - start
        if proc.returncode:
            failures.append((kernel, proc.returncode))
            print(f"Failed {kernel} ({proc.returncode}, {seconds:.1f}s)", flush=True)
        else:
            print(f"Passed {kernel} ({seconds:.1f}s)", flush=True)
    if failures:
        raise SystemExit(f"Kernel failures: {failures}")
    print(f"All {len(kernels)} requested kernel checks passed.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--only", nargs="+", help="select a subset from Check.lean")
    parser.add_argument("--kernels", nargs="+", choices=KERNELS, default=list(KERNELS))
    args = parser.parse_args()
    os.environ.setdefault("LEAN_NUM_THREADS", "6")
    inspect_sources()
    run("lake", "build", "Directions")
    audit(run("lake", "env", "lean", "Check.lean", capture=True))
    names = re.findall(r"^#print axioms (\S+)", (ROOT / "Check.lean").read_text("utf-8"), re.M)
    if args.only and not set(args.only) <= set(names):
        raise SystemExit("Selected theorem(s) must be in Check.lean.")
    with TemporaryDirectory(prefix="directions-") as td:
        replay(Path(td), args.kernels, args.only or names)


if __name__ == "__main__":
    main()
