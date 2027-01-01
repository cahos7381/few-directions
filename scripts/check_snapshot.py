"""Compare four source inventories and replay records without invoking Lean.

Use Python 3.10 or later from a clean checkout. This is an integrity check.
Use verify_all.py and the independent verify.py programs to check the proofs.
"""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import os
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
STUDIES = {
    "eleven-roots": "Fourteen",
    "cotangent-sums": "CotTrio",
    "residue-directions": "Directions",
}


def require(ok, msg):
    if not ok:
        raise SystemExit(msg)


def check_files(base):
    manifest = base / "SHA256SUMS"
    listed = set()
    for line in manifest.read_text(encoding="utf-8").splitlines():
        digest, name = line.split("  ", 1)
        path = base / name
        require(name not in listed and path.resolve().is_relative_to(base),
                f"Invalid entry {name} under {base.name}")
        require(path.is_file() and sha256(path.read_bytes()).hexdigest() == digest,
                f"Missing or changed {base.name}/{name}")
        listed.add(name)
    print(f"{base.name}: {len(listed)} file checksums match.")


def check_record(base, module):
    main = base == ROOT
    checker = "scripts/verify_all.py" if main else "verify.py"
    report = "integrated.txt" if main else "replay.log"
    env = dict(os.environ, PYTHONUTF8="1")
    inventory = subprocess.check_output(
        [sys.executable, checker, "--list"], env=env, cwd=base, encoding="utf-8"
    ).splitlines()
    folder = base / "verification"
    saved = (folder / "sources.txt").read_text(encoding="utf-8").splitlines()
    require(inventory == saved, f"Source inventory mismatch under {module}")
    first = next(i+1 for i, row in enumerate(saved) if row.startswith("Source SHA-256 "))
    items = saved[first:]
    require(len(set(items)) == len(items) == int(saved[0].split()[-1]),
            f"Invalid module count under {module}")
    log = (folder / report).read_text(encoding="utf-8")
    require(log.splitlines()[:first] == saved[:first], f"Stale {report} for {module}")
    for pattern in (r"^OK (\S+)$", r"^Verified (\S+) \d+$", r"^replaying (\S+)$"):
        require(Counter(re.findall(pattern, log, re.M)) == Counter(items),
                f"Incomplete record for {module}, pattern {pattern}")
    count = sum(map(int, re.findall(r"^Verified \S+ (\d+)$", log, re.M)))
    totals = re.findall(
        r"^Constants (\d+), theorem constants (\d+), public theorem constants (\d+)$", log, re.M
    )
    require(len(totals) == 1, f"Missing or duplicate totals for {module}")
    constants, theorems, public = map(int, totals[0])
    require(0 <= public <= theorems <= constants == count, f"Inconsistent totals for {module}")
    expected = [
        "All local constants passed the axiom check.",
        f"Kernel replay of all {len(items)} local modules passed.",
        f"replaying {module} with --fresh",
        "Complete closure replayed from an empty environment.",
    ]
    for line in expected:
        require(line in log, f"Missing {module} record for {line}")
    require(not re.search(r"error:|warning:|sorryAx|Traceback", log),
            f"Unexpected diagnostics in {report} for {module}")
    print(f"{module}: {len(items)} modules, inventory and replay record agree.")


def check_research():
    """Check clients and match the ten export records to a second export from the joint build."""
    import research as r
    groups = r.GROUPS
    profiles = {p.stem for p in (ROOT / "scripts" / "claims").glob("*.lean")}
    require(profiles == set(groups), "Client files disagree with the export index")
    for group, targets in groups.items():
        require(targets and len(set(targets)) == len(targets), f"Repeated target in {group}")
        require((ROOT / (group + ".lean")).is_file(), f"Missing root {group}")
    folder = r.RECORDS
    claims = (folder / "claims.txt").read_text(encoding="utf-8")
    require(claims.splitlines()[0] == "Client and target SHA-256 " + r.source_digest(),
            "Stale statement clients or target lists")
    require(re.findall(r"^Client (\S+)$", claims, re.M) == list(groups), "Missing clients")
    reports = re.split(r"^Client \S+\n", claims, flags=re.M)[1:]
    checks = sum(r.validate_claims(group, part) for group, part in zip(groups, reports))
    require(claims.rstrip().endswith(f"Client statements passed. {checks} axiom reports."),
            "Incomplete statement audit")
    match = (folder / "compare.txt").read_text(encoding="utf-8")
    require(re.findall(r"^Group (\S+)$", match, re.M) == list(groups), "Missing exported groups")
    require(re.findall(r"^Matches recorded export (\S+)$", match, re.M) == list(groups),
            "Incomplete export comparison")
    for group, comparison in zip(groups, re.split(r"^Group \S+\n", match, flags=re.M)[1:]):
        log = (folder / (group + ".txt")).read_text(encoding="utf-8")
        for record in (log, comparison):
            require(re.findall(r"^Target (\S+)$", record, re.M) == groups[group],
                    f"Export target mismatch for {group}")
            require(len(r.FINGERPRINT.findall(record)) == 1 and
                    r.FINGERPRINT.findall(record) == r.FINGERPRINT.findall(log),
                    f"Export digest mismatch for {group}")
            require(not re.search(r"error:|warning:|sorryAx|Traceback|^Failed ", record, re.M),
                    f"Unexpected diagnostics in the {group} export")
        for tag in ("Running", "Passed"):
            require(Counter(re.findall(rf"^{tag} (\S+)", log, re.M)) == Counter(list(r.KERNELS)),
                    f"Missing or repeated checker record for {group}")
        require(log.rstrip().endswith(f"All {len(r.KERNELS)} requested kernel checks passed."),
                f"Incomplete export record for {group}")
        accepted = re.findall(
            r"^(con-leche|con-ron): accepted ([1-9]\d*) declarations \(--verified\)$", log, re.M
        )
        require(sorted(k for k, _ in accepted) == ["con-leche", "con-ron"] and
                accepted[0][1] == accepted[1][1],
                f"Inconsistent declaration counts in the {group} export")
        require(len(re.findall(r"^checked [1-9]\d* declarations$", log, re.M)) == 1,
                f"Missing lean4lean declaration count for {group}")
    unique = len(set().union(*groups.values()))
    print(f"Research: {checks} axiom reports, {len(groups)} groups, {unique} distinct export targets.")


def main():
    check_record(ROOT, "FewDirections")
    check_research()
    for name, module in STUDIES.items():
        base = ROOT / "studies" / name
        check_files(base)
        check_record(base, module)
    print("All recorded inventories agree. This command does not recompile the proofs.")


if __name__ == "__main__":
    main()
