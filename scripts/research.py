"""Check statement clients or export selected theorems from a completed build.

After lake build (or with --build as in VERIFICATION.md):
    python scripts/research.py claims
    python scripts/research.py export Grid31
    python scripts/research.py compare
See --help for filters. Comparison computes hashes only and never runs a checker.
"""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from threading import Lock
from time import monotonic
import argparse
import json
import os
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
SCRIPTS = ROOT / "scripts"
RECORDS = ROOT / "verification" / "research"
TARGET_FILE = SCRIPTS / "export_targets.json"
GROUPS = json.loads(TARGET_FILE.read_text(encoding="utf-8"))
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
KERNELS = {
    "leanchecker": ["--silent", "--from-export"],
    "leanchecker-paranoid": ["--silent", "--from-export"],
    "lean4lean": ["--import"],
    "nanoda_bin": [],
    "con-leche": [],
    "con-ron": [],
}
FINGERPRINT = re.compile(r"^Export ([\d,]+) bytes, SHA-256 ([0-9a-f]{64})$", re.M)


def require(value, reason):
    if not value:
        raise SystemExit(reason)


def source_digest():
    result = sha256()
    for f in [TARGET_FILE, *(SCRIPTS / "claims" / (k + ".lean") for k in GROUPS)]:
        result.update(f.relative_to(ROOT).as_posix().encode() + b"\n")
        result.update(f.read_text(encoding="utf-8").encode() + b"\n")
    return result.hexdigest()


def client_names(group):
    raw = (SCRIPTS / "claims" / (group + ".lean")).read_text(encoding="utf-8")
    require(re.findall(r"^import (\S+)$", raw, re.M) == [group], f"Bad import in {group}")
    require(not re.search(r"\b(sorry|admit|unsafe|native_decide|axiom|sorryAx|implemented_by|extern)\b", raw),
            f"Unexpected token in {group} client")
    names = re.findall(r"^#print axioms (\S+)$", raw, re.M)
    require(names and len(names) == len(set(names)), f"Missing or repeated client tests in {group}")
    return [n if "." in n else group.removesuffix("31") + "Client." + n for n in names]


def validate_claims(group, output):
    names = client_names(group)
    matches = re.findall(
        r"^'(\S+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)[ \t]*$",
        output, re.M,
    )
    require([m[0] for m in matches] == names, f"Unexpected client audit for {group}")
    for name, deps in matches:
        unexpected = {s.strip() for s in deps.split(",") if s.strip()} - STANDARD
        require(not unexpected, f"{name} depends on {unexpected}")
    require(not re.search(r"error:|warning:|sorryAx|Traceback", output), f"Diagnostics for {group}")
    return len(names)


def check_clients(groups, env):
    fingerprint = source_digest()
    print("Client and target SHA-256", fingerprint, flush=True)
    total = 0
    for group in groups:
        print("Client", group, flush=True)
        proc = subprocess.run(
            ["lean", "-j4", "-s65536", "-DautoImplicit=false", "-DwarningAsError=true",
             "-R", str(ROOT), f"scripts/claims/{group}.lean"],
            cwd=ROOT, env=env, encoding="utf-8", stderr=subprocess.STDOUT, stdout=subprocess.PIPE,
        )
        print(proc.stdout, end="", flush=True)
        require(proc.returncode == 0, f"Client failed for {group}")
        total += validate_claims(group, proc.stdout)
    require(fingerprint == source_digest(), "Client sources changed during the check")
    print("Client statements passed.", total, "axiom reports.")


def programs(env, names):
    prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT, env=env,
                                     encoding="utf-8").strip()
    tools = {k: shutil.which(k, path=str(Path(prefix) / "bin")) for k in names}
    absent = [k for k in tools if not tools[k]]
    require(not absent, f"Missing tools in the Lean distribution: {absent}")
    return tools


def export(group, targets, path, env, tools):
    print(f"Exporting {len(targets)} declarations and their dependencies", flush=True)
    for name in targets:
        print("Target", name, flush=True)
    with path.open("xb") as out:
        subprocess.run([tools["leanexport"], group, "--", *targets],
                       cwd=ROOT, env=env, stdout=out, check=True)
    digest = sha256()
    with path.open("rb") as f:
        header = json.loads(f.readline())
        require("meta" in header, "Unexpected export header")
        print(header, flush=True)
        f.seek(0)
        for block in iter(lambda: f.read(1024 * 1024), b""):
            digest.update(block)
    n = path.stat().st_size
    require(n >= 1024, "Truncated or empty export")
    pair = (f"{n:,}", digest.hexdigest())
    print(f"Export {pair[0]} bytes, SHA-256 {pair[1]}", flush=True)
    return pair


def recheck(path, env, tools, kernels, jobs):
    config = path.with_name("nanoda.json")
    config.write_text(json.dumps({
        "use_stdin": False, "export_file_path": str(path),
        "permitted_axioms": sorted(STANDARD), "unpermitted_axiom_hard_error": True,
        "num_threads": 4, "nat_extension": True, "string_extension": True,
    }), encoding="utf-8")

    # Two checkers writing to an inherited file can split each other's lines.
    # Forward only complete lines and serialize the status messages with them.
    lock = Lock()

    def report(line):
        with lock:
            print(line, flush=True)

    def replay(kernel):
        report(f"Running {kernel}")
        target = config if kernel == "nanoda_bin" else path
        start = monotonic()
        with subprocess.Popen([tools[kernel], *KERNELS[kernel], str(target)],
                              cwd=path.parent, env=env, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, encoding="utf-8", errors="replace") as proc:
            for line in proc.stdout:
                report(line.rstrip("\r\n"))
            result = proc.wait()
        seconds = monotonic() - start
        if result:
            report(f"Failed {kernel} ({result}, {seconds:.1f}s)")
            return False
        report(f"Passed {kernel} ({seconds:.1f}s)")
        return True

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        results = list(pool.map(replay, kernels))
    require(all(results), "Kernel check failed")
    print(f"All {len(kernels)} requested kernel checks passed.", flush=True)


def run_group(group, folder, args, env, tools):
    path = folder / "proof.ndjson"
    targets = args.only or GROUPS[group]
    pair = export(group, targets, path, env, tools)
    if args.action == "compare":
        record = (RECORDS / (group + ".txt")).read_text(encoding="utf-8")
        require(FINGERPRINT.findall(record) == [pair], f"Export bytes differ for {group}")
        print("Matches recorded export", group, flush=True)
    else:
        recheck(path, env, tools, args.kernels, args.jobs)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("claims", "export", "compare"))
    parser.add_argument("groups", nargs="*", help="root names, e.g. Power31 Grid31 (default: all)")
    parser.add_argument("--env", action="store_true", help="use LEAN_PATH instead of lake env")
    parser.add_argument("--build", type=Path, help="directory retained by verify_all.py --build")
    parser.add_argument("--keep", type=Path, help="new directory to keep exports, by group")
    parser.add_argument("--only", nargs="+", help="restrict a single export to these target names")
    parser.add_argument("--kernels", nargs="+", choices=KERNELS, help="limit export checks")
    parser.add_argument("--jobs", type=int, default=1, help="concurrent checkers per export")
    args = parser.parse_args()
    groups = args.groups or list(GROUPS)
    if set(groups) - GROUPS.keys() or len(groups) != len(set(groups)):
        parser.error("Choose distinct roots from " + ", ".join(GROUPS))
    if args.action != "export" and (args.only or args.kernels or args.jobs != 1):
        parser.error("--only, --kernels and --jobs require the export action")
    if args.keep and args.action == "claims":
        parser.error("No exports to retain for claims")
    if args.only and (len(groups) != 1 or set(args.only) - set(GROUPS[groups[0]])
                      or len(set(args.only)) != len(args.only)):
        parser.error("--only requires distinct targets from a single group")
    if args.action == "export":
        args.kernels = args.kernels or list(KERNELS)
        if args.jobs < 1 or len(args.kernels) != len(set(args.kernels)):
            parser.error("Use at least one job and distinct checkers")
    env = dict(os.environ, LEAN_ABORT_ON_PANIC="1")
    env.setdefault("LEAN_NUM_THREADS", "4")
    if not args.env:
        env["LEAN_PATH"] = subprocess.check_output(
            ["lake", "env", sys.executable, "-X", "utf8", "-c",
             "import os; print(os.environ['LEAN_PATH'])"],
            cwd=ROOT, encoding="utf-8").strip()
    require(env.get("LEAN_PATH"), "Need LEAN_PATH with --env")
    if args.build:
        build = args.build.resolve()
        for group in groups:
            require((build / (group + ".olean")).is_file(), f"Missing compiled root {group}")
        env["LEAN_PATH"] = str(build) + os.pathsep + env["LEAN_PATH"]
    if args.action == "claims":
        check_clients(groups, env)
        return
    tools = programs(env, ["leanexport", *(args.kernels or [])])
    if args.keep:
        args.keep = args.keep.resolve()
        args.keep.mkdir(parents=True, exist_ok=False)
    for group in groups:
        print("Group", group, flush=True)
        if args.keep:
            folder = args.keep / group
            folder.mkdir()
            run_group(group, folder, args, env, tools)
        else:
            with TemporaryDirectory(prefix="few-directions-") as temp:
                run_group(group, Path(temp), args, env, tools)


if __name__ == "__main__":
    main()
