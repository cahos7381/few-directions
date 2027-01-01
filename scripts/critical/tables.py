# SPDX-License-Identifier: Apache-2.0
# Few Directions Project
"""Read this repository's Lean literals and the Markdown appendix.

The parser recognises only the current coordinate formats. It neither
elaborates Lean nor evaluates any expressions taken from the source tree.
"""
import ast
from collections import defaultdict
from dataclasses import dataclass
from functools import cache
from pathlib import Path
import re

from geometry import VectorSpec

ROOT = Path(__file__).resolve().parents[2]


@cache
def source(module: str) -> str:
    path = ROOT.joinpath(*module.split(".")).with_suffix(".lean")
    return path.read_text(encoding="utf-8")


def unchanged(text: str, *parts: str) -> None:
    """Flag changes to formulas transcribed below for manual review."""
    flat = "".join(text.split())
    for part in parts:
        assert "".join(part.split()) in flat, f"review expression {part!r}"


def numbers(text: str):
    text = text.replace("⟨", "(").replace("⟩", ")")
    assert re.fullmatch(r"[\s0-9,()\[\]\-]+", text)
    return ast.literal_eval(text)


def literal(module: str, name: str) -> list:
    pattern = rf"^def {name} : List [^:=]+ := (\[.*?\])(?=\s*(?:\n\w+ |\Z))"
    found = re.search(pattern, source(module), re.M | re.S)
    assert found, f"expected a literal list at {module}.{name}"
    return numbers(found[1])


def central_models() -> list[tuple[int, list[VectorSpec]]]:
    unchanged(source("Critical31.Geometry.CriticalModels"), "insert 0 (H ∪ H.image Neg.neg)")
    unchanged(source("Atlas31.Models.AtlasVector"),
              "⟨((p.xa:ℝ) + p.xb * Real.sqrt d) / p.den, ((p.ya:ℝ) + p.yb * Real.sqrt d) / p.den⟩",
              "doubled (W.flatten.map (V.eval d)).toFinset")
    unchanged(source("Atlas31.Assembly.AtlasClosed"), "def model (q : Spec) := points q.1 q.2")
    unchanged(source("Atlas31.Models.AtlasSpecs"),
              "def specs : List Spec := rational ++ extras ++ singles ++ repeated",
              "def catalogue := specs.map model")
    unchanged(source("Atlas31.Assembly.SporadicList"),
              "def sporadics : List (Finset ℂ) := Atlas.catalogue ++ asymmetric")
    specs = []
    for base, n in [("rational", 65), ("extras", 26), ("singles", 7)]:
        text = source("Atlas31.Models.Atlas" + base.title())
        names = re.search(rf"^def {base} : List Spec := \[([^\]]+)\]", text, re.M)
        assert names
        order = [item.strip() for item in names[1].split(",")]
        assert order == [f"{base}{i}" for i in range(n)]
        for name in order:
            match = re.search(rf"^def {name} : Spec := (.*)$", text, re.M)
            assert match, f"missing {name}"
            specs.append(numbers(match[1]))
    specs.extend(literal("Atlas31.Repeated.SmallAtlas", "repeated"))
    assert len(specs) == 110
    return [(d, [p for ray in rays for p in ray]) for d, rays in specs]


def check_tail() -> None:
    unchanged(source("Atlas31.Asymmetric.LowModels"),
              "insert 0 (S ∪ S.image (fun x => (-t) • x))",
              "def tri (t : ℝ) : Finset ℂ := {1,-I,(t-1) • I-1}",
              "def thorn (t : ℝ) : Finset ℂ := {1,-I,I-t • (1:ℂ),(t+2) • (1:ℂ)}",
              "def pent (a : ℝ) : Finset ℂ := {1,-I,a • I-1,a • (1-I),I-a • (1:ℂ)}",
              "def triangle (t : ℝ) := arms t (tri t)",
              "def spike (t : ℝ) := arms t (thorn t)",
              "def pentagram (a : ℝ) := arms (a+1) (pent a)",
              "def r : ℝ := Real.sqrt 2",
              "7/5 < h ∧ h < 3/2",
              "[triangle 2,triangle g,spike r,pentagram g,"
              "Tripod.shape g g,Tripod.shape (h*h) h,Tripod.shape (k+k) k]")
    unchanged(source("Atlas31.Asymmetric.TripodBasic"),
              "def axes : Finset ℂ := {1,-I,I-1}",
              "def coeffs (q t : ℝ) : Finset ℝ := {1,q,-t,-(t*q)}",
              "def eval (w : ℂ × ℝ) : ℂ := w.2 • w.1",
              "insert 0 ((axes ×ˢ coeffs q t).image eval)")
    unchanged(source("Atlas31.Asymmetric.LowOverRoots"),
              "h^3=h^2+1", "2*g-1 = Real.sqrt 5", "2*k-1 = Real.sqrt 3")
    unchanged(source("Odd31.FullIndex"),
              "Atlas.specs.map Prod.fst ++ [1,5,2,5,5,0,3]",
              "if d=0 then h ∈ K else Real.sqrt d ∈ K")
    unchanged(source("Odd31.Punctures.PunctureCensus"),
              "Atlas.orbitTable ++ [3,5,7,3,5,5,5]")


class LeanTables:
    def __init__(self):
        check_tail()
        self.models = central_models()
        self.sizes = literal("Odd31.Order.OrderExtras", "sizes")
        self.fields = [d for d, _ in self.models] + [1, 5, 2, 5, 5, 0, 3]
        self.scores = (literal("Odd31.Order.OrderTags", "tags")
                       + literal("Odd31.Order.OrderTail", "tailTags"))
        self.signed = (literal("Odd31.Automorphisms.OrderAutoSymmetric", "symmetricStats")
                       + literal("Odd31.Automorphisms.OrderAutoTripod", "asymmetricStats"))
        self.orbits = literal("Odd31.Index.MarkTable", "orbitTable") + [3, 5, 7, 3, 5, 5, 5]
        for column in (self.sizes, self.fields, self.scores, self.signed, self.orbits):
            assert len(column) == 117
        maxima = re.findall(r"^theorem optimum(\d+) : Optimal \(atIndex \1\) (\d+) :=",
                            source("Odd31.Segments.SystemBounds"), re.M)
        self.failures = {int(i)+1: int(v) for i, v in maxima}
        assert self.failures == {14: 13, 24: 14, 42: 21, 90: 15}


def example29() -> list[tuple[int, int]]:
    pts = literal("Odd31.Segments.SystemExample29", "pts")
    unchanged(source("Odd31.SystemExample29Final"),
              "exampleSet.card = 29 ∧ ¬Collinear ℝ (exampleSet : Set ℂ) ∧"
              "(lines exampleSet).card = 30 ∧ Optimal exampleSet 25")
    expected = {(x, y) for x in (-3, 3) for y in range(-8, 9, 2)}
    expected.update((0, y) for y in range(-4, 5))
    expected.update([(-1, 0), (1, 0)])
    assert len(pts) == 29 and set(pts) == expected, "unexpected 29-point set"
    return pts


@dataclass
class Row:
    number: int
    size: int
    field: int
    order: int
    signed: tuple[int, int]
    orbits: int
    maximum: int
    formula: str


def catalogue() -> list[Row]:
    text = (ROOT / "research" / "CriticalCatalogue.md").read_text(encoding="utf-8")
    unchanged(text,
              r"\{(0,0),\pm(1,0),\pm(0,1)\}\ \cup\ \bigcup_{v\in S}\{v,-v\}",
              r"g=\frac{1+\sqrt5}{2}", "h^3=h^2+1", r"\frac75<h<\frac32",
              r"k=\frac{1+\sqrt3}{2}", r"U(t,S)=\{(0,0)\}\cup S\cup(-tS)",
              r"A(t)&=\{(1,0),(0,-1),(-1,t-1)\}",
              r"B(t)&=\{(1,0),(0,-1),(-t,1),(t+2,0)\}",
              r"C(g)&=\{(1,0),(0,-1),(-1,g),(g,-g),(-g,1)\}",
              r"W=\{(1,0),(0,-1),(-1,1)\}",
              r"V(q,t)=\{(0,0)\}\cup\{av:v\in W,\ a\in\{1,q,-t,-tq\}\}")
    rows = []
    summary = []
    for line in text.splitlines():
        if not re.match(r"^\|\s*\d+\s*\|", line):
            continue
        cells = [x.strip() for x in line.strip("|").split("|")]
        if len(cells) == 2:  # The appendix ends with an order-type summary.
            summary.append((int(cells[0]), cells[1]))
            continue
        assert len(cells) == 8, line
        i, n, d, order, signs, p, maximum, formula = cells
        a, b = map(int, signs.split(","))
        value = int(maximum.strip("*"))
        first = int(order.strip("*"))
        assert order == (i if first == int(i) else f"**{first}**"), f"order markup on row {i}"
        assert maximum == (str(value) if value == int(n)-1 else f"**{value}**"), f"maximum markup on row {i}"
        assert d in {"1", "2", "3", "5", "c"}, f"field label on row {i}"
        rows.append(Row(int(i), int(n), 0 if d == "c" else int(d),
                        first, (a, b), int(p), value, formula))
    assert [r.number for r in rows] == list(range(1, 118)), "expected entries 1 through 117"
    by_type = defaultdict(list)
    for row in rows:
        by_type[row.size, row.order].append(row.number)
    by_size = defaultdict(list)
    for (size, _), group in sorted(by_type.items()):
        if len(group) > 1:
            by_size[size].append(str(tuple(group)))
    expected = [(size, ", ".join(groups)) for size, groups in by_size.items()]
    assert summary == expected, "check the repeated order types in the summary table"
    return rows


def linear(text: str) -> tuple[int, int]:
    """Read a+b*r with the printed unit coefficients suppressed."""
    if re.fullmatch(r"-?\d+", text):
        return int(text), 0
    m = re.fullmatch(r"(?:(-?\d+)([+-])|(-?))(\d*)r", text)
    assert m, text
    sign = -1 if (m[2] or m[3]) == "-" else 1
    return int(m[1] or 0), sign * int(m[4] or 1)


def vectors(formula: str) -> list[VectorSpec]:
    spec = [(1, 0, 0, 0, 1), (0, 0, 1, 0, 1)]
    for token in formula.replace("<br>", " ").replace("−", "-").split():
        m = re.fullmatch(r"\(([^,]+),([^,]+)\)(?:/(\d+))?", token)
        assert m, token
        spec.append((*linear(m[1]), *linear(m[2]), int(m[3] or 1)))
    return spec
