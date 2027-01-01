"""Generate or check the module index for the ten research roots."""
import argparse
from collections import defaultdict
from pathlib import Path
from research import GROUPS, ROOT


def index():
    lines = [
        "# Research modules",
        "",
        "[Reading guide](README.md) · [Earlier modules](../MODULES.md) · "
        "[Build and proof checks](../VERIFICATION.md)",
        "",
        "The links below use the filename as the label and the namespace of the "
        "import as the heading. Each root has its own [statement tests](../scripts/claims). "
        "The counts include the root file itself.",
        "",
        " · ".join(f"[{k}](#{k.lower()})" for k in GROUPS),
    ]
    for group in GROUPS:
        sections = defaultdict(list)
        files = sorted((ROOT / group).rglob("*.lean"),
                       key=lambda p: p.relative_to(ROOT).as_posix().casefold())
        for file in [ROOT / (group + ".lean"), *files]:
            path = file.relative_to(ROOT)
            section = ".".join(path.parts[:-1]) or group
            sections[section].append(f"[{file.stem}](../{path.as_posix()})")
        count = sum(map(len, sections.values()))
        lines.extend(["", f"## {group}", "", f"{count} modules · [Client](../scripts/claims/{group}.lean) · "
                      f"[Export checks](../verification/research/{group}.txt)"])
        for section in sorted(sections):
            if section != group:
                lines.extend(["", f"### {section}"])
            row = sections[section]
            for i in range(0, len(row), 5):
                lines.extend(["", " · ".join(row[i:i+5])])
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="replace research/Modules.md")
    args = parser.parse_args()
    out = ROOT / "research" / "Modules.md"
    content = index()
    if args.write:
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(content, encoding="utf-8", newline="\n")
    elif not out.is_file() or out.read_text(encoding="utf-8") != content:
        raise SystemExit("Review research/Modules.md before using --write")
    print(f"Indexed {len(GROUPS)} roots and {content.count('.lean)')-len(GROUPS)} modules.")


if __name__ == "__main__":
    main()
