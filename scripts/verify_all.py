"""Build the whole project, audit imported constants and replay in Lean's kernel.

Run from the project directory after lake exe cache get.
    python scripts/verify_all.py --jobs 3 --fresh
The --env option uses LEAN_PATH for dependencies instead of invoking lake env.
"""
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import hashlib
import os
import re
import subprocess
import sys
import time

BASE = Path(__file__).resolve().parents[1]
p = argparse.ArgumentParser(description=__doc__)
p.add_argument("--jobs", type=int, default=3)
p.add_argument("--fresh", action="store_true", help="also replay every imported dependency")
p.add_argument("--env", action="store_true", help="use an existing LEAN_PATH for Lean and Mathlib")
p.add_argument("--list", action="store_true", help="inspect source inventory and digest, then stop")
p.add_argument("--build", type=Path, help="use this new directory and retain compiled modules")
args = p.parse_args()
if args.jobs < 1:
    p.error("at least one job is required")
sources = {}
prefixes = (
    "Directions",
    "Lift30",
    "Addenda",
    "Frontier",
    "Power31",
    "Critical31",
    "Atlas31",
    "Lehmer31",
    "Odd31",
    "Profile31",
    "Facets31",
    "Toric31",
    "Mixed31",
    "Grid31",
    "FewDirections",
)
for prefix in prefixes:
    sources[prefix] = BASE/(prefix + ".lean")
    for src in sorted((BASE/prefix).rglob("*.lean")):
        sources[".".join(src.relative_to(BASE).with_suffix("").parts)] = src
raw = {m: f.read_text(encoding="utf-8-sig") for m, f in sources.items()}
audit = (BASE/"CheckAll.lean").read_text(encoding="utf-8-sig")
deps = {}
digest = hashlib.sha256()
for m in sorted(sources):
    s = raw[m]
    digest.update((m+"\n"+s+"\n").encode("utf-8"))
    if re.search(r"\b(sorry|admit|unsafe|native_decide|axiom|sorryAx|implemented_by|extern)\b", s):
        raise SystemExit("Unexpected token in "+m)
    imports = set(re.findall(r"^(?:(?:public|private|meta)\s+)*import\s+([\w.]+)", s, re.M))
    deps[m] = {x for x in imports if not x.startswith("Mathlib.")}
    if deps[m] - sources.keys():
        raise SystemExit(f"Missing import in {m} {deps[m] - sources.keys()}")
seen, todo = set(), ["FewDirections"]
while todo:
    m = todo.pop()
    if m not in seen:
        seen.add(m)
        todo.extend(deps[m])
if seen != set(sources):
    raise SystemExit("Modules outside the import closure "+str(sorted(sources.keys()-seen)))
digest.update(("CheckAll\n"+audit+"\n").encode("utf-8"))
print("Local modules", len(sources))
for prefix in prefixes:
    print(prefix, sum(x.split(".")[0] == prefix for x in sources))
for file in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
    digest.update((file+"\n"+(BASE/file).read_text(encoding="utf-8-sig")+"\n").encode("utf-8"))
print("Source SHA-256 with LF endings and module names", digest.hexdigest(), flush=True)
if args.list:
    print("\n".join(sorted(sources)))
    sys.exit(0)
start = time.monotonic()
env = dict(os.environ, LEAN_NUM_THREADS="4")
lp = env["LEAN_PATH"] if args.env else subprocess.check_output(
    ["lake","env",sys.executable,"-c","import os; print(os.environ['LEAN_PATH'])"],
    cwd=BASE, text=True).strip()

def run(*cmd):
    proc = subprocess.run([str(c) for c in cmd], cwd=BASE, env=env, encoding="utf-8",
                          errors="replace", stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if proc.returncode or any(s in proc.stdout for s in ("error:", "warning:", "sorryAx")):
        print(proc.stdout[-6000:], flush=True)
        raise RuntimeError("Diagnostics in "+" ".join(map(str,cmd)))
    return proc.stdout

def build_and_check(out):
    for m in sources:
        out.joinpath(*m.split(".")).parent.mkdir(parents=True, exist_ok=True)
    env["LEAN_PATH"] = str(out)+os.pathsep+lp
    print(run("lean","--version").strip(), flush=True)
    def compile_one(m):
        src = sources[m]
        if src.read_text(encoding="utf-8-sig") != raw[m]:
            raise RuntimeError("Source changed during check "+m)
        target = out.joinpath(*m.split(".")).with_suffix(".olean")
        # The Bernstein subdivision certificates contain deeply nested terms.
        stack = "-s262144" if m.startswith("Addenda.Asymptotics.") else "-s65536"
        run("lean","-j4",stack,"-DautoImplicit=false","-R",BASE,"-o",target,src)

    need = {m: len(d) for m,d in deps.items()}
    children = {m: [] for m in sources}
    for m, ds in deps.items():
        for d in ds:
            children[d].append(m)
    ready = [m for m in sources if need[m] == 0]
    running, completed = {}, set()
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while ready or running:
            while ready and len(running) < args.jobs:
                m = ready.pop()
                running[pool.submit(compile_one,m)] = m
            done,_ = wait(running,return_when=FIRST_COMPLETED)
            for job in done:
                job.result()
                name = running.pop(job)
                completed.add(name)
                print("OK",name,flush=True)
                for m in children[name]:
                    need[m] -= 1
                    if not need[m]:
                        ready.append(m)
    if completed != set(sources):
        raise SystemExit("Dependency cycle among "+str(sorted(sources.keys()-completed)))
    print("Compilation time in seconds",round(time.monotonic()-start),flush=True)
    log = run("lean","-j4","-s65536","-DautoImplicit=false","-R",BASE,"CheckAll.lean")
    verified = set(re.findall(r"^Verified (\S+) \d+$",log,re.M))
    if set(sources) != verified:
        raise RuntimeError("Mismatch in constant audit "+str(sorted(set(sources)^verified)))
    # The complete axiom check includes private declarations. Keep the record
    # compact by reporting the count for every module and the overall totals.
    for line in log.splitlines():
        if not line.startswith("Checked "):
            print(line)
    print("All local constants passed the axiom check.",flush=True)
    replayed = set()
    for prefix in prefixes:
        print("Checking",prefix,flush=True)
        log = run("leanchecker","-v",prefix)
        print(log,end="",flush=True)
        replayed.update(re.findall(r"^replaying (\S+)$",log,re.M))
    if set(sources)-replayed:
        raise RuntimeError("No kernel replay for "+str(sorted(set(sources)-replayed)))
    print("Kernel replay of all",len(sources),"local modules passed.",flush=True)
    if args.fresh:
        print("Checking all imports from an empty environment.",flush=True)
        full = run("leanchecker","--fresh","-v","FewDirections")
        if "replaying FewDirections with --fresh" not in full:
            raise RuntimeError("No fresh replay reported")
        print(full,end="",flush=True)
        print("Complete closure replayed from an empty environment.",flush=True)
    if any(raw[m]!=src.read_text(encoding="utf-8-sig") for m,src in sources.items()):
        raise RuntimeError("A source file changed during verification")
    if audit != (BASE/"CheckAll.lean").read_text(encoding="utf-8-sig"):
        raise RuntimeError("The audit changed during verification")
    print("Total time in seconds",round(time.monotonic()-start),flush=True)

if args.build:
    out = args.build.resolve()
    out.mkdir(parents=True,exist_ok=False)
    build_and_check(out)
else:
    with TemporaryDirectory(prefix="few_directions_") as tmp:
        build_and_check(Path(tmp))
