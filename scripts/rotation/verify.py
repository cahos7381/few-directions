"""Run from the built repository with lake env python scripts/rotation/verify.py."""

import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
CHECKS = {
    "Rotation29": (
        "Volterra.poly_cap29",
        "Volterra.interval_bound29",
        "Kinetic.Setting.sharp_ac29",
        "Kinetic.Setting.lower_bound29",
    ),
    "Envelope29": (
        "RotationEnvelope29.six",
        "RotationEnvelope29.all_degrees",
        "RotationEnvelope29.limit_series",
        "RotationEnvelope29.gap",
    ),
    "Audit29": (
        "RotationEnvelope29.mem_old",
        "RotationEnvelope29.mem_new",
        "RotationEnvelope29.range_width",
        "RotationEnvelope29.strict_gain",
    ),
}
REPORT = re.compile(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def check(module, directory, env):
    print(f"Checking {module}.lean", flush=True)
    result = subprocess.run(
        ["lean", "-j1", "-M3072", "-s65536", "-DautoImplicit=false",
         "-R", str(HERE), "-o", str(directory / (module + ".olean")),
         str(HERE / (module + ".lean"))],
        cwd=ROOT, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        encoding="utf-8",
    )
    print(result.stdout, end="", flush=True)
    if result.returncode or REPORT.sub("", result.stdout).strip():
        raise SystemExit(f"Lean reported an error or unexpected output in {module}.")
    reports = REPORT.findall(result.stdout)
    if [name for name, _ in reports] != ["Directions." + n for n in CHECKS[module]]:
        raise SystemExit(f"Unexpected axiom reports in {module}.")
    for name, axioms in reports:
        extra = {a.strip() for a in axioms.split(",")} - ALLOWED
        if extra:
            raise SystemExit(f"Unexpected axioms for {name}: {sorted(extra)}")


def main():
    if not os.environ.get("LEAN_PATH"):
        raise SystemExit("Run lake env python scripts/rotation/verify.py from the repository root.")
    with TemporaryDirectory(prefix="rotation-") as tmp:
        env = dict(os.environ, LEAN_NUM_THREADS="1")
        env["LEAN_PATH"] = tmp + os.pathsep + env["LEAN_PATH"]
        for module in CHECKS:
            check(module, Path(tmp), env)
        for module in CHECKS:
            result = subprocess.run(
                ["leanchecker", "-v", module], cwd=ROOT, env=env,
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf-8",
            )
            print(result.stdout, end="", flush=True)
            if result.returncode or f"replaying {module}" not in result.stdout.splitlines():
                raise SystemExit(f"Local replay failed for {module}.")
    print(f"Passed {sum(map(len, CHECKS.values()))} axiom checks.")


if __name__ == "__main__":
    main()
