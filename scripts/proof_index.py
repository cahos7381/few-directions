"""Build or check the module index and count transitive local imports."""

from argparse import ArgumentParser
from collections import defaultdict
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
INDEX = ROOT / "MODULES.md"
IMPORT = re.compile(r"^(?:(?:public|meta)\s+)*import\s+(Directions\.[\w.]+)\b", re.M)


def render():
    sources = [ROOT / "Directions.lean", *(ROOT / "Directions").rglob("*.lean")]
    paths = {".".join(f.relative_to(ROOT).with_suffix("").parts): f for f in sources}
    graph = {s: set(IMPORT.findall(f.read_text("utf-8-sig"))) for s, f in paths.items()}

    def reachable(start):
        result, todo = set(), [start]
        while todo:
            current = todo.pop()
            if current in result:
                continue
            if current not in graph:
                raise ValueError(f"Missing local import {current}")
            result.add(current)
            todo.extend(graph[current])
        return result

    full = reachable("Directions") - {"Directions"}
    unused = set(graph) - full - {"Directions"}
    if unused:
        raise ValueError(f"Unreachable modules: {sorted(unused)}")
    strict = reachable("Directions.JamisonLiteral")
    margin = reachable("Directions.JamisonEscapeClassification")
    if full != strict | margin:
        raise ValueError("Check the two entry points against Directions.lean.")
    sections = defaultdict(list)
    for name in sorted(full, key=str.casefold):
        short = name.removeprefix("Directions.")
        section = "Vendor" if short.startswith("Vendor.") else short[0]
        sections[section].append(f"[{short}]({paths[name].relative_to(ROOT).as_posix()})")

    lines = [
        "# Lean proof index",
        "",
        "Start with the [Cartesian definitions](Directions/Mantle27LiteralStatement.lean) "
        "and [strict theorem](Directions/JamisonLiteral.lean). "
        "The [classification guide](CLASSIFICATION.md) explains the wider interval.",
        "",
        f"[Directions.lean](Directions.lean) imports {len(full):,} local modules transitively. "
        "The table counts each entry point itself and its local imports once. "
        "It excludes Mathlib and the root file.",
        "",
        "| Entry point | Modules |",
        "| --- | ---: |",
        f"| [Strict rigidity and sharpness](Directions/JamisonLiteral.lean) | {len(strict):,} |",
        f"| [Classification up to a fixed ratio](Directions/JamisonEscapeClassification.lean) | {len(margin):,} |",
        f"| Shared by both | {len(strict & margin):,} |",
        f"| Needed in addition to the strict proof | {len(margin - strict):,} |",
        "",
        "## All modules",
        "",
        "The links omit the common prefix `Directions.`. "
        "The [source notes](THIRD_PARTY.md) describe the vendored proofs. "
        "Run `python scripts/proof_index.py` to check this list.",
        "",
    ]
    keys = sorted(sections, key=lambda k: (len(k) > 1, k))
    lines.extend([" · ".join(f"[{k}](#{k.lower()})" for k in keys), ""])
    for key in keys:
        lines.extend([f"### {key}", ""])
        links = sections[key]
        for i in range(0, len(links), 6):
            lines.extend([" · ".join(links[i:i+6]), ""])
    return "\n".join(lines)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate MODULES.md")
    args = parser.parse_args()
    data = render()
    if args.write:
        INDEX.write_bytes(data.encode("utf-8"))
    elif INDEX.read_text("utf-8") != data:
        raise SystemExit("Index differs. Review local changes before using --write.")
    print("\n".join(data.splitlines()[4:12]))
