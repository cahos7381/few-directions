# SPDX-License-Identifier: Apache-2.0
# Few Directions Project
"""Recompute the 117 rows of research/CriticalCatalogue.md and the 29-point example."""
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
import sys

if sys.version_info < (3, 10):
    raise SystemExit("Python 3.10 or later is required.")
if not __debug__:
    raise SystemExit("Assertions are required. Remove -O, -OO or PYTHONOPTIMIZE.")
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))

from geometry import Configuration, Ring, centred, check_classical, last_seven, q
from segments import check_maximum
from tables import LeanTables, Row, catalogue, example29, vectors

TAIL = (
    r"$U(2,A(2))$", r"$U(g,A(g))$", r"$U(\sqrt{2},B(\sqrt{2}))$",
    r"$U(g+1,C(g))$", r"$V(g,g)$", r"$V(h^2,h)$", r"$V(2k,k)$",
)


def check_row(row: Row, tables: LeanTables) -> Configuration:
    i = row.number
    j = i - 1
    assert row.field == tables.fields[j], "field label"
    ring = Ring(row.field)
    if i <= 110:
        spec = vectors(row.formula)
        assert sorted(spec) == sorted(tables.models[j][1]), "coordinates differ from Lean"
        points, den = centred(spec)
    else:
        assert row.formula == TAIL[i-111], "asymmetric model"
        points, den = last_seven(i, ring)
        if i <= 114:
            check_classical(i, points, den, ring)
    P = Configuration(points, ring)
    assert P.n == row.size == tables.sizes[j], "size"
    P.prepare_critical(i, den)
    assert P.score() == tables.scores[j], "side-count score"
    signed, orbits = P.symmetries()
    assert signed == row.signed == tables.signed[j], "signed automorphism counts"
    assert orbits == row.orbits == tables.orbits[j], "point orbits"
    assert row.maximum == tables.failures.get(i, P.n-1), "segment maximum"
    check_maximum(P, row.maximum)
    return P


def check_counts(rows: list[Row]) -> None:
    assert sum(r.orbits for r in rows) == 691
    assert sum(r.orbits for r in rows[110:]) == 33
    assert len({r.order for r in rows[:110]}) == 103
    assert len({r.order for r in rows[110:]}) == 6
    assert Counter(r.field for r in rows) == {1: 75, 2: 18, 3: 2, 5: 21, 0: 1}
    # Check the finite part of the common-field calculation. The field
    # degree statements and the possibility of each profile are in Lean.
    profiles = []
    for length in range(5):
        for generators in combinations([2, 3, 5, 0], length):
            allowed = {1, *generators}
            selected = [r for r in rows if r.field in allowed]
            a = len(selected)
            o = len({r.order for r in selected})
            p = sum(r.orbits for r in selected)
            x, y, z, h = (j in allowed for j in (2, 3, 5, 0))
            assert a == 75 + 18*x + 2*y + 21*z + h
            assert o == 75 + 15*x + 2*y + 15*z + (x or z) + (h or z)
            assert p == 485 + 89*x + 9*y + 103*z + 5*h
            degree = (3 if h else 1) * 2**(x+y+z)
            profiles.append((degree, (a, o, p)))
    expected = {1: (75, 75, 485), 2: (96, 92, 588), 4: (114, 107, 677),
                8: (116, 109, 686), 24: (117, 109, 691)}
    for d in range(1, 25):
        options = [values for degree, values in profiles if degree <= d]
        best = tuple(map(max, zip(*options)))
        assert best == expected[max(k for k in expected if k <= d)] and best in options


def main() -> None:
    rows = catalogue()
    tables = LeanTables()
    first = {}
    repeats = defaultdict(list)
    for row in rows:
        try:
            P = check_row(row, tables)
            score = P.score()
            assert first.setdefault(score, row.number) == row.order, "order-type index"
            if tables.scores.count(score) > 1:
                # A different score rules out every order isomorphism.
                # For matching scores test the actual bijections.
                for other in repeats[score]:
                    maps = list(P.maps_to(other))
                    assert maps, "equal score without an order isomorphism"
                    assert not any(P.parallel(other, f) for _, f in maps), "parallel types agree"
                repeats[score].append(P)
        except (AssertionError, ValueError) as error:
            raise AssertionError(f"catalogue entry {row.number} failed: {error}") from error
    assert len(first) == 109
    assert sorted(len(group) for group in repeats.values()) == [2]*6 + [3]
    check_counts(rows)
    print("Checked 117 coordinate models, 109 order types and 117 distinct parallel types.")
    print("Checked signed automorphisms, 691 deletion classes and 16 field profiles.")
    print("Checked 117 segment maxima. The four exceptions are entries 14, 24, 42 and 90.")
    H = Configuration([(q(x), q(y)) for x, y in example29()], Ring(1))
    assert H.directions == 30
    assert check_maximum(H, 25) == 232
    print("Checked the 29-point example with 30 directions, 232 primitive segments and maximum 25.")


if __name__ == "__main__":
    main()
