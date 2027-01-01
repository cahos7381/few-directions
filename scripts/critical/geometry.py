# SPDX-License-Identifier: Apache-2.0
# Few Directions Project
"""Exact planar calculations for the coordinate table.

Clear a single positive denominator per point set. A field element then
has integer coefficients in 1, r, r^2. The third coefficient vanishes in
rational and quadratic examples. Field label 0 denotes the cubic root h.
"""
from functools import cmp_to_key
from itertools import combinations
from math import isqrt, lcm

Scalar = tuple[int, int, int]
Point = tuple[Scalar, Scalar]
VectorSpec = tuple[int, int, int, int, int]


def q(a: int, b: int = 0, c: int = 0) -> Scalar:
    return a, b, c


ZERO = q(0)
ORIGIN = ZERO, ZERO


def add(x: Scalar, y: Scalar) -> Scalar:
    return x[0] + y[0], x[1] + y[1], x[2] + y[2]


def neg(x: Scalar) -> Scalar:
    return -x[0], -x[1], -x[2]


def opposite(p: Point) -> Point:
    return neg(p[0]), neg(p[1])


class Ring:
    """Integer polynomials reduced by r^2 = d or h^3 = h^2 + 1."""

    def __init__(self, d: int):
        assert d in (0, 1, 2, 3, 5)
        self.d = d
        self.den = b = 10**10
        if d:
            self.low = isqrt(d * b**2)
        else:
            # The cubic is increasing here. Certify both rational endpoints.
            self.low = a = 14655712318
            assert a**3 - a**2 * b - b**3 < 0 < (a+1)**3 - (a+1)**2 * b - b**3

    def mul(self, x: Scalar, y: Scalar) -> Scalar:
        a, b, c = x
        e, f, g = y
        if self.d:
            return a*e + b*f*self.d, a*f + b*e, 0
        # h^4 = 1 + h + h^2
        u = b*g + c*f + c*g
        return a*e + u, a*f + b*e + c*g, a*g + b*f + c*e + u

    def sign(self, x: Scalar) -> int:
        a, b, c = x
        if not b and not c:
            return (a > 0) - (a < 0)
        # Use enclosing intervals with integer endpoints scaled by den^2.
        lo, hi, den = self.low, self.low + 1, self.den
        lower = a*den**2 + b*den*(lo if b >= 0 else hi) + c*(lo if c >= 0 else hi)**2
        upper = a*den**2 + b*den*(hi if b >= 0 else lo) + c*(hi if c >= 0 else lo)**2
        assert lower > 0 or upper < 0, ("unresolved sign", self.d, x)
        return 1 if lower > 0 else -1

    def det(self, p: Point, v: Point) -> Scalar:
        return add(self.mul(p[0], v[1]), neg(self.mul(p[1], v[0])))

    def scale(self, a: Scalar, p: Point) -> Point:
        return self.mul(a, p[0]), self.mul(a, p[1])

    def combine(self, a: Scalar, p: Point, b: Scalar, v: Point) -> Point:
        x, y = self.scale(a, p), self.scale(b, v)
        return add(x[0], y[0]), add(x[1], y[1])


def centred(spec: list[VectorSpec]) -> tuple[list[Point], int]:
    den = lcm(*(v[-1] for v in spec))
    half = []
    for a, b, c, f, e in spec:
        assert e > 0
        k = den // e
        half.append((q(a*k, b*k), q(c*k, f*k)))
    return [ORIGIN] + half + list(map(opposite, half)), den


def last_seven(i: int, ring: Ring) -> tuple[list[Point], int]:
    """Transcribe the formulas for U and V, returning points and scale."""

    def arms(t: Scalar, vectors: list[Point], den: int) -> tuple[list[Point], int]:
        # Both the list of vectors and the positive multiplier t have
        # denominator den. Multiply U(t,S) by den^2.
        first = [ring.scale(q(den), v) for v in vectors]
        second = [ring.scale(neg(t), v) for v in vectors]
        return [ORIGIN] + first + second, den**2

    twice_g = q(1, 1)
    r = q(0, 1)
    if i in (111, 112):
        t = q(4) if i == 111 else twice_g
        return arms(t, [(q(2), ZERO), (ZERO, q(-2)), (q(-2), add(t, q(-2)))], 2)
    if i == 113:
        return arms(r, [(q(1), ZERO), (ZERO, q(-1)), (neg(r), q(1)), (add(r, q(2)), ZERO)], 1)
    if i == 114:
        return arms(q(3, 1), [
            (q(2), ZERO), (ZERO, q(-2)), (q(-2), twice_g),
            (twice_g, neg(twice_g)), (neg(twice_g), q(2)),
        ], 2)

    # For V, b and t are the numerators of the two positive parameters.
    b, t, den = {
        115: (twice_g, twice_g, 2),
        116: (q(0, 0, 1), r, 1),
        117: (q(2, 2), q(1, 1), 2),
    }[i]
    assert ring.mul(t, b) == ring.mul(q(den), add(b, q(den)))
    coeffs = [q(den), b, neg(t), neg(add(b, q(den)))]
    axes = [(q(1), ZERO), (ZERO, q(-1)), (q(-1), q(1))]
    return [ORIGIN] + [ring.scale(z, v) for v in axes for z in coeffs], den


def check_classical(i: int, points: list[Point], den: int, ring: Ring) -> None:
    """Exact coordinate comparisons in the historical note of Critical.md."""
    if i == 111:
        # Fano triangle. The centroid is the origin and the other points are midpoints.
        a, b, c = points[4:]
        assert ring.det(a, b) != ZERO
        assert ring.combine(q(1), a, q(1), b) == opposite(c)
        assert {ring.scale(q(2), p) for p in points[1:4]} == {
            ring.combine(q(1), v, q(1), w) for v, w in combinations((a, b, c), 2)}
    elif i == 112:
        # Golden kite. Compare twice the image coordinates, clearing the common denominator.
        img = set()
        for x, y in points:
            u = ring.mul(q(-1, 1), x)
            img.add((u, add(add(ring.mul(q(4), y), u), q(2*den))))
        expected = [(ZERO, q(-2)), (ZERO, q(2)), (ZERO, q(4, 2)),
                    (q(-2), ZERO), (q(2), ZERO), (q(-1, 1), q(1, 1)), (q(1, -1), q(1, 1))]
        assert img == {ring.scale(q(den), p) for p in expected}
    elif i == 113:
        # Spike. In twice the image, the two off-axis pairs have heights sqrt(2) and -2.
        img = {(ring.mul(q(-2), y), add(ring.mul(q(-2), x), ring.mul(q(0, -1), y)))
               for x, y in points}
        expected = [(ZERO, y) for y in (q(-4, -2), q(-2), ZERO, q(0, 2), q(4, 4))]
        expected += [(q(2*s), q(0, 1)) for s in (-1, 1)]
        expected += [(q(0, 2*s), q(-2)) for s in (-1, 1)]
        assert img == {ring.scale(q(den), p) for p in expected}
    elif i == 114:
        # Pentagram. Order the two pentagons alike and check the diagonal intersections.
        v = [points[j] for j in (1, 4, 2, 5, 3)]
        w = [points[j] for j in (6, 9, 7, 10, 8)]
        assert ring.det(v[0], v[1]) != ZERO
        for j in range(5):
            assert ring.scale(q(2), w[j]) == ring.scale(q(-3, -1), v[j])
            assert ring.combine(q(2), v[j-1], q(2), v[(j+1) % 5]) == ring.scale(q(-1, 1), v[j])
            for s in (-1, 1):
                crossing = ring.combine(q(3, -1), w[(j+s) % 5], q(-1, 1), w[(j+3*s) % 5])
                assert crossing == ring.scale(q(2), v[j])


class Configuration:
    """Turn signs, direction classes and order isomorphisms of a finite set."""

    def __init__(self, points: list[Point], ring: Ring):
        self.ring = ring
        self.points = points
        self.n = len(points)
        assert self.n == len(set(points))
        indices = range(self.n)
        self.area = A = [[ring.det(x, y) for y in points] for x in points]
        # det(b-a,c-a) = det(a,b) + det(b,c) + det(c,a).
        self.turn = [
            [[ring.sign(add(add(A[a][b], A[b][c]), A[c][a])) for c in indices]
             for b in indices] for a in indices
        ]
        self.edge = [[-1] * self.n for _ in indices]
        representatives = []
        for a, b in combinations(indices, 2):
            x, y = points[a], points[b]
            v = add(x[0], neg(y[0])), add(x[1], neg(y[1]))
            for colour, w in enumerate(representatives):
                if ring.det(v, w) == ZERO:
                    break
            else:
                colour = len(representatives)
                representatives.append(v)
            self.edge[a][b] = self.edge[b][a] = colour
        self.directions = len(representatives)
        assert self.directions > 1

    def score(self) -> int:
        return sum(sum(sum(row)**2 for row in matrix)**2 for matrix in self.turn)

    def balanced(self, a: int) -> bool:
        # For each line ab choose a transversal ac. Signs against ac
        # distinguish the two open rays based at a.
        t = self.turn[a]
        for b in range(self.n):
            if b == a:
                continue
            c = next(j for j, s in enumerate(t[b]) if s)
            if sum(t[x][c] for x in range(self.n) if t[b][x] == 0):
                return False
        return True

    def sorted_rays(self) -> list[list[int]]:
        def half(i):
            x, y = self.points[i]
            return self.ring.sign(y) < 0 or (y == ZERO and self.ring.sign(x) < 0)

        def compare(i, j):
            if half(i) != half(j):
                return 1 if half(i) else -1
            if self.area[i][j] != ZERO:
                return -self.ring.sign(self.area[i][j])
            # Along one ray sort by increasing distance from the origin.
            h = 0 if self.points[i][0] != ZERO else 1
            x, y = self.points[i][h], self.points[j][h]
            return self.ring.sign(x) * self.ring.sign(add(x, neg(y)))

        rays = []
        for j in sorted(range(1, self.n), key=cmp_to_key(compare)):
            if not rays or self.area[j][rays[-1][0]] != ZERO or half(j) != half(rays[-1][0]):
                rays.append([])
            rays[-1].append(j)
        return rays

    def prepare_critical(self, number: int, den: int) -> None:
        points = self.points
        assert self.n % 2 and self.directions == self.n - 1
        assert points[0] == ORIGIN
        assert [i for i in range(self.n) if self.balanced(i)] == [0]
        assert (set(points) == set(map(opposite, points))) == (number <= 110)
        # The displayed frame uses the origin, (1,0) and (0,-1).
        assert (q(den), ZERO) in points and (ZERO, q(-den)) in points
        assert any(b or c for p in points for _, b, c in p) == (self.ring.d != 1)
        self.rays = self.sorted_rays()
        if number <= 110:
            sizes = [len(ray) for ray in self.rays]
            if number <= 91:
                assert min(sizes) == 1 < max(sizes)
            elif number <= 98:
                assert max(sizes) == 1
            else:
                assert min(sizes) >= 2
        for missing in range(self.n):
            indices = [i for i in range(self.n) if i != missing]
            assert len({self.edge[a][b] for a, b in combinations(indices, 2)}) == self.directions

    def maps_to(self, other: "Configuration"):
        """Enumerate order isomorphisms by the image of the first ray.

        The unique balanced point is intrinsic. Order preserves betweenness
        and determines cyclic order up to reversal. Thus the starting ray
        and one sign determine a candidate. Check every unordered triple.
        """
        s = len(self.rays)
        if self.n != other.n or s != len(other.rays):
            return
        triples = list(combinations(range(self.n), 3))
        for sign in (1, -1):
            for j in range(s):
                f = [0] * self.n
                for k, ray in enumerate(self.rays):
                    target = other.rays[(j + sign*k) % s]
                    if len(ray) != len(target):
                        break
                    for a, b in zip(ray, target):
                        f[a] = b
                else:
                    if all(self.turn[a][b][c] == sign * other.turn[f[a]][f[b]][f[c]]
                           for a, b, c in triples):
                        yield sign, f

    def affine(self, f: list[int]) -> bool:
        # A self-map fixes the origin. Test its linear extension on all
        # points by clearing the determinant of a basis.
        x, y = self.rays[0][0], self.rays[1][0]
        ring, P, A = self.ring, self.points, self.area
        assert A[x][y] != ZERO and A[f[x]][f[y]] != ZERO
        return all(
            ring.scale(A[x][y], P[f[j]]) == ring.combine(A[j][y], P[f[x]], A[x][j], P[f[y]])
            for j in range(self.n)
        )

    def parallel(self, other: "Configuration", f: list[int]) -> bool:
        labels = {}
        for a, b in combinations(range(self.n), 2):
            d, e = self.edge[a][b], other.edge[f[a]][f[b]]
            if labels.setdefault(d, e) != e:
                return False
        return len(set(labels.values())) == len(labels)

    def symmetries(self) -> tuple[tuple[int, int], int]:
        group = list(self.maps_to(self))
        assert group and all(self.affine(f) and self.parallel(self, f) for _, f in group)
        positive = sum(sign == 1 for sign, _ in group)
        orbits = {min(f[j] for _, f in group) for j in range(self.n)}
        return (positive, len(group) - positive), len(orbits)
