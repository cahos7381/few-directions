"""Check local imports and the proof guides. Use --write to refresh the guides."""

import argparse
from collections import defaultdict
from graphlib import TopologicalSorter
from html import escape
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parents[1]
PROOFS = ROOT / "Directions"
IMPORT = re.compile(r"^(?:(?:public|meta)\s+)*import\s+(Directions\.[\w.]+)\b", re.M)
HEADING = re.compile(r"^# (.+)$", re.M)
DECL = re.compile(r"^(?:private\s+)?(?:noncomputable\s+)?(?:theorem|lemma|def|structure)\s+(\S+)", re.M)
PREFIX = "Directions."
DEFINITIONS = "Mantle27LiteralStatement"
STRICT = "JamisonLiteral"
WIDER = "JamisonEscapeClassification"
DEGREE = "FieldDegree"

# Entry modules stay at the library root. Supporting files are grouped by the
# first milestone that uses them, so all dependencies are in this or a prior stage.
STAGES = [
    ("Occupancy", "Direction counts on marked subsets", "JamisonOccupancy",
     "Count the missing directions on a marked subset and follow the consequences for the convex hull."),
    ("NearMinimum", "Rigidity near the minimum", "Jamison",
     r"For an excess of $k$ directions, this earlier bound assumes $10^{84}(k+10)^7\le n^4$."),
    ("Conic", "The principal conic and the first failure", "JamisonFirstFailure",
     "Assume a principal conic exists. Identify the exceptional configurations and the least direction count of a failure in each residue class."),
    ("Reduction", "Reduction to three analytic inputs", "JamisonSharpBridge",
     "Read the three hypotheses on limiting measures and see how they imply the sharp bound."),
    ("Rigidity", "Sharp rigidity and equality", "JamisonSharpRigidity",
     "Follow the analytic argument to the rigidity theorem and the first failure in each residue class."),
    ("Coordinates", "The theorem in Cartesian coordinates", STRICT,
     "Relate slopes to projective directions and trigonometric vertices to roots of unity."),
    ("Rotation", "The cost of a half-turn", "JamisonRotationBudget",
     "A full half-turn requires at least $69880/45961$ units of slope mass."),
    ("Margin", "Classification up to 751n/500", "JamisonExplicitMargin",
     "Study the two exceptional families and the gap in the number of distinct distances."),
    ("Classification", "The wider classification", WIDER,
     r"For each fixed $3/2 < c < 69880/45961$, classify all sufficiently large failures with $m\le cn$."),
    ("Arithmetic", "Fields, lattices and the totient", "FieldArithmetic",
     "Recover cyclotomic traces from directions, construct points over a specified field, "
     "and prove the analytic estimates including the Mertens product."),
    ("Staircase", "The least field degree under a direction budget", DEGREE,
     "Minimize the totient over admissible orders. Compute the full cluster set on each step, "
     "at each transition and along arithmetic progressions. See [Paper II](../../paper/field-degree/README.md)."),
]


def read_graph():
    files = [ROOT / "Directions.lean", *PROOFS.rglob("*.lean")]
    paths = {".".join(f.relative_to(ROOT).with_suffix("").parts): f for f in files}
    texts = {k: p.read_text("utf-8-sig") for k, p in paths.items()}
    graph = {k: set(IMPORT.findall(t)) for k, t in texts.items()}
    missing = set().union(*graph.values()) - graph.keys()
    if missing:
        raise ValueError(f"Missing imports: {sorted(missing)}")
    # Detect cycles even in a component that the umbrella module cannot reach.
    TopologicalSorter(graph).prepare()

    def closure(name):
        seen, pending = set(), [name]
        while pending:
            k = pending.pop()
            if k not in seen:
                seen.add(k)
                pending.extend(graph[k] - seen)
        return seen

    full = closure("Directions") - {"Directions"}
    unused = graph.keys() - full - {"Directions"}
    if unused:
        raise ValueError(f"Unreachable modules: {sorted(unused)}")
    strict, wider = closure(PREFIX + STRICT), closure(PREFIX + WIDER)
    degree = closure(PREFIX + DEGREE)
    if strict | wider | degree != full:
        raise ValueError("The three public entry points must cover the library.")
    entries = {PREFIX + n for _, _, n, _ in STAGES} | {PREFIX + DEFINITIONS}
    vendor = {n for n in full if n.startswith(PREFIX + "Vendor.")}
    if {k for k in full if paths[k].parent == PROOFS} != entries:
        raise ValueError("Check the entry points in Directions/.")
    groups = {}
    seen = set(vendor)
    for folder, _, entry, _ in STAGES:
        required = closure(PREFIX + entry)
        new = required - seen
        expected = {k for k in full if k.startswith(PREFIX + folder + ".")}
        if new - entries != expected:
            raise ValueError(f"Review {folder}/: {sorted((new - entries) ^ expected)}")
        if PREFIX + entry not in new:
            raise ValueError(f"Stage {entry} is already used by a previous stage.")
        groups[folder] = sorted(expected, key=str.casefold)
        seen |= required
    if seen != full:
        raise ValueError("Some local files are missing from the stage index.")
    return paths, texts, groups, strict, wider, degree, vendor


def overview(groups, strict, wider, degree, vendor):
    total = len(strict | wider | degree)
    rows = [
        "# Guide to the proofs of Papers I and II",
        "",
        "[Paper I](../paper/README.md) · [Paper II](../paper/field-degree/README.md) · "
        "[Alphabetical index](../MODULES.md) · "
        "[Verification](../VERIFICATION.md) · [Project overview](../README.md)",
        "",
        "This guide follows the original `Directions` library. Continue to "
        "[Paper III](../Lift30/README.md) for the general-position staircase, "
        "the principal conic and simultaneous deletion.",
        "",
        "## Where to start",
        "",
        "1. **Read the statement.** The [coordinate definitions](Mantle27LiteralStatement.lean) "
        "use only Mathlib. The last theorem in [JamisonLiteral.lean](JamisonLiteral.lean) "
        "spells out the quantifiers and the infinite family of equality examples.",
        "2. **Trace the proof.** Start at [sharp rigidity](JamisonSharpRigidity.lean) "
        "and follow its imports backwards, or use the [paper guide](../paper/README.md) "
        "to find a particular argument.",
        "3. **Go beyond the bound.** Read the [two exceptional families](../CLASSIFICATION.md), "
        "then the [classification theorem](JamisonEscapeClassification.lean).",
        "4. **Study the field degree.** [FieldDegree.lean](FieldDegree.lean) defines the cost "
        "using Cartesian coordinates and states the cluster set using strictly increasing subsequences. "
        "[JamisonStaircase.lean](Staircase/JamisonStaircase.lean) includes the progression law.",
        "",
        "## Proof stages",
        "",
        "The second column opens the result. The first opens a list of its supporting files, "
        "with earlier dependencies listed under the first stage that uses them.",
        "",
        "| Supporting files | Entry point | Files in folder |",
        "| --- | --- | ---: |",
    ]
    for folder, title, entry, _ in STAGES:
        rows.append(f"| [{title}]({folder}/README.md) | [{entry}]({entry}.lean) | {len(groups[folder])} |")
    rows += [
        "",
        f"The {len(groups)} folders contain {sum(map(len, groups.values())):,} supporting modules. "
        f"This directory also has {len(groups)} entry points and the coordinate definitions. "
        f"The remaining {len(vendor)} modules are [third-party proofs](../THIRD_PARTY.md).",
        "",
        "## How much does each result use?",
        "",
        f"[Directions.lean](../Directions.lean) imports the three main results. Together they use {total:,} local "
        "modules. Each count includes the result itself and its transitive local imports. "
        "Mathlib and the umbrella module are excluded.",
        "",
        "| Scope | Modules |",
        "| --- | ---: |",
        f"| Strict rigidity and sharpness | {len(strict):,} |",
        f"| Wider classification | {len(wider):,} |",
        f"| Shared by the two rigidity results | {len(strict & wider):,} |",
        f"| Additional modules for the wider classification | {len(wider - strict):,} |",
        f"| Field degree and staircase | {len(degree):,} |",
        f"| Shared by the two papers | {len((strict | wider) & degree):,} |",
        f"| Additional modules for Paper II | {len(degree - (strict | wider)):,} |",
        "",
        "## Updating imports from the original layout",
        "",
        "The [first complete version](https://github.com/cahos7381/few-directions/tree/"
        "bd2e0db5c2b4e4f803b13b3434e60c220d77f415) kept the supporting files in one directory. "
        "Version 0.2.0 keeps the same public theorem names. The imports `Directions`, "
        "`Directions.JamisonLiteral` and `Directions.JamisonEscapeClassification` still work.",
        "",
        "For a supporting module, find the filename in the [alphabetical index](../MODULES.md) "
        "and include its folder in the import. For example, replace "
        "`import Directions.JamisonBlocks` with `import Directions.Conic.JamisonBlocks`.",
    ]
    return rows


def description(text):
    heading = HEADING.search(text)
    if heading:
        return (escape(heading[1].strip(), quote=False).replace("|", "&#124;")
                .replace("*", "&#42;").replace("_", "&#95;")
                .replace("[", "&#91;").replace("]", "&#93;"))
    return ", ".join(f"`{name}`" for name in DECL.findall(text)[:3])


def chapter(stage, names, texts, paths):
    _, title, entry, summary = stage
    guide = "field-degree/README.md" if entry in ("FieldArithmetic", DEGREE) else "README.md"
    groups = defaultdict(list)
    for k in names:
        groups[paths[k].stem[0]].append(k)
    rows = [
        f"# {title}",
        "",
        f"[Proof guide](../README.md) · [Paper guide](../../paper/{guide}) · "
        "[All modules](../../MODULES.md)",
        "",
        summary,
        "",
        f"**Entry point** · [{entry}.lean](../{entry}.lean)",
        "",
        f"## Supporting modules ({len(names):,})",
        "",
        "Descriptions use the source headings where available. Otherwise the list shows "
        "the first few declaration names.",
        "",
    ]
    if len(groups) > 1:
        rows += [" · ".join(f"[{c}](#{c.lower()})" for c in groups), ""]
    for letter, keys in groups.items():
        if len(groups) > 1:
            rows.extend([f"### {letter}", ""])
        for k in keys:
            rows.append(f"- [{paths[k].stem}]({paths[k].name}) — {description(texts[k])}")
        rows.append("")
    return rows


def alphabetical(paths, names):
    sections = defaultdict(list)
    for k in sorted(names, key=lambda key: paths[key].stem.casefold()):
        short = k.removeprefix(PREFIX)
        vendor = short.startswith("Vendor.")
        label = short if vendor else paths[k].stem
        section = "Vendor" if vendor else label[0]
        sections[section].append(f"[{label}]({paths[k].relative_to(ROOT).as_posix()})")
    keys = sorted(sections, key=lambda k: (len(k) > 1, k))
    rows = [
        "# Lean module indexes",
        "",
        "[Papers I and II](#directions) · [Paper III and companions](Lift30/MODULES.md) · "
        "[Additional results](Addenda/MODULES.md) · [Partial results](Frontier/MODULES.md) · "
        "[Research guides](research/README.md) · [New module index](research/Modules.md) · "
        "[Independent studies](studies/README.md)",
        "",
        "## Directions",
        "",
        "[Browse by proof stage](Directions/README.md) · [Read the statement](Directions/JamisonLiteral.lean) · "
        "[Check the proof](VERIFICATION.md)",
        "",
        f"Find any of the {len(names):,} modules under `Directions/` by filename. For example, "
        "[JamisonBlocks](Directions/Conic/JamisonBlocks.lean) is imported as "
        "`Directions.Conic.JamisonBlocks`. The [third-party proofs](THIRD_PARTY.md) are listed at the end.",
        "",
        " · ".join(f"[{k}](#{k.lower()})" for k in keys),
        "",
    ]
    for key in keys:
        rows.extend([f"### {key}", ""])
        links = sections[key]
        for i in range(0, len(links), 5):
            rows.extend([" · ".join(links[i:i+5]), ""])
    return rows


def grouped_index(package, name):
    """Group each extension by folder, linking every module from its short name."""
    root = ROOT / package
    docs = sorted(root.rglob("*.lean"), key=lambda p: p.relative_to(root).as_posix().casefold())
    groups = {}
    for path in docs:
        rel = path.relative_to(root)
        groups.setdefault(rel.parent.as_posix(), []).append(rel)
    def label(key):
        return "Entry points" if key == "." else key.replace("/", " ")
    keys = sorted(groups, key=str.casefold)
    lines = [
        f"# {name}",
        "",
        f"[Overview](README.md) · [Import {package}](../{package}.lean) · "
        "[All indexes](../MODULES.md) · [Verification](../VERIFICATION.md)",
        "",
        f"The {len(docs):,} files below are grouped by folder and sorted by file name. "
        f"To import one file, start with `{package}.` and replace the slashes in its "
        "relative path with dots. Omit the `.lean` suffix.",
        "",
        " · ".join(f"[{label(k)}](#{label(k).lower().replace(' ', '-')})" for k in keys),
        "",
    ]
    for key in keys:
        lines += [f"## {label(key)}", ""]
        links = [f"[{p.stem}]({p.as_posix()})" for p in groups[key]]
        for j in range(0, len(links), 5):
            lines += [" · ".join(links[j:j+5]), ""]
    return lines


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate the indexes and proof guides")
    args = parser.parse_args()
    paths, texts, groups, strict, wider, degree, vendor = read_graph()
    full = strict | wider | degree
    pages = {
        ROOT / "MODULES.md": alphabetical(paths, full),
        PROOFS / "README.md": overview(groups, strict, wider, degree, vendor),
    }
    for stage in STAGES:
        folder = stage[0]
        pages[PROOFS / folder / "README.md"] = chapter(stage, groups[folder], texts, paths)
    for package, name in [("Lift30", "Paper III and companion modules"),
                          ("Addenda", "Additional results and methods"),
                          ("Frontier", "Partial results on open problems")]:
        pages[ROOT / package / "MODULES.md"] = grouped_index(package, name)
    stale = []
    for path, lines in pages.items():
        content = "\n".join(lines).rstrip() + "\n\n<!-- Generated by scripts/proof_index.py -->\n"
        if args.write:
            path.write_bytes(content.encode("utf-8"))
        elif not path.exists() or path.read_text("utf-8") != content:
            stale.append(path.relative_to(ROOT).as_posix())
    if stale:
        raise SystemExit(f"Review the following guides before using --write: {', '.join(stale)}")
    print(f"{len(full):,} Directions modules in {len(groups)} proof stages, {len(pages)} guides in all.")
    print(f"Strict proof {len(strict):,}, wider result {len(wider):,}, shared {len(strict & wider):,}.")
    print(f"Field degree {len(degree):,}, shared with Paper I {len(degree & (strict | wider)):,}.")


if __name__ == "__main__":
    main()
