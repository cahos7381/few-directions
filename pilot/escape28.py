"""Exact polynomial check for a radial obstruction to the moving-cut argument.

The planar probability density is 2 |z|^2 / pi on the unit disk.  For a line
at distance b from the origin write W = 1 - b^2.  Its rescaled half-chord
density at depth t is 1 - 2 W t + W t^2.  For symmetric tails of depth r,
retain the outer sub-tail of depth z <= r as the complement of the test mass.

This file uses only integer arithmetic and fractions from the Python standard
library.  It checks polynomial nonnegativity, independently of the geometric
reduction of general masks to symmetric tails in notes/escape28.md.
"""
from fractions import Fraction as F
from itertools import product
from math import comb, lcm


class Polynomial(dict):
    def __init__(self, arg=0):
        if not isinstance(arg, dict):
            arg = {(0, 0, 0): arg}
        super().__init__({e: F(v) for e, v in arg.items() if v})

    def __add__(self, rhs):
        ans = dict(self)
        for e, v in Polynomial(rhs).items():
            ans[e] = ans.get(e, 0) + v
        return Polynomial(ans)

    __radd__ = __add__

    def __mul__(self, rhs):
        ans = {}
        for e, a in self.items():
            for d, b in Polynomial(rhs).items():
                k = tuple(i + j for i, j in zip(e, d))
                ans[k] = ans.get(k, 0) + a * b
        return Polynomial(ans)

    __rmul__ = __mul__

    def __neg__(self):
        return self * (-1)

    def __sub__(self, rhs):
        return self + (-rhs)

    def __rsub__(self, lhs):
        return -self + lhs

    def __pow__(self, n):
        ans = Polynomial(1)
        for _ in range(n):
            ans *= self
        return ans


W = Polynomial({(1, 0, 0): 1})
r = Polynomial({(0, 1, 0): 1})
v = Polynomial({(0, 0, 1): 1})


def mul(a, b):
    out = [Polynomial() for _ in range(len(a) + len(b) - 1)]
    for i, p in enumerate(a):
        for j, q in enumerate(b):
            out[i + j] += p * q
    return out


def primitive(poly):
    return [Polynomial()] + [p * F(1, i + 1) for i, p in enumerate(poly)]


def evaluate(poly, x):
    return sum(p * (x**i) for i, p in enumerate(poly))


def certificate(c):
    density = [1, -2 * W, W]
    first = mul([1, -1], density)
    n = primitive(density)
    a = primitive(first)
    m = primitive(mul(first, n))
    z = r * v
    nr, ar, mr = (evaluate(f, r) for f in (n, a, m))
    nz, az, mz = (evaluate(f, z) for f in (n, a, m))
    total = 2 * evaluate(n, 1)
    bound = (total + nr) * (2 * ar) - 4 * mr
    bound += (2 * nr - total - 4 * nz) * (2 * az) + 8 * mz
    p = c * (nr - nz) - W * bound
    assert all(j > 0 for i, j, k in p)
    return Polynomial({(i, j - 1, k): x for (i, j, k), x in p.items()})


def bernstein(poly):
    """Convert a power series to tensor-product Bernstein coefficients."""
    deg = tuple(map(max, zip(*poly)))
    coeffs = {}
    for u in product(*(range(d + 1) for d in deg)):
        total = F(0)
        for e, a in poly.items():
            if any(i < j for i, j in zip(u, e)):
                continue
            for n, i, j in zip(deg, u, e):
                a *= F(comb(i, j), comb(n, j))
            total += a
        coeffs[u] = total
    scale = lcm(*(x.denominator for x in coeffs.values()))
    return deg, {k: int(y * scale) for k, y in coeffs.items()}, scale


def split(deg, box, axis):
    """One de Casteljau split, multiplying both boxes by 2^degree."""
    n = deg[axis]
    left, right = {}, {}
    for u in box:
        if u[axis]:
            continue

        def key(i):
            return u[:axis] + (i,) + u[axis + 1 :]

        row = [box[key(i)] for i in range(n + 1)]
        for j in range(n + 1):
            left[key(j)] = row[0] << (n - j)
            right[key(n - j)] = row[-1] << (n - j)
            row = [p + q for p, q in zip(row, row[1:])]
    return left, right


def verify(deg, box, depth=0):
    if min(box.values()) >= 0:
        return 1, depth
    if depth >= 30:
        raise ValueError("Subdivision inconclusive")
    children = split(deg, box, depth % 3)
    counts = [verify(deg, child, depth + 1) for child in children]
    return sum(x for x, _ in counts), max(y for _, y in counts)


def main():
    c = F(83, 50)
    p = certificate(c)
    deg, box, scale = bernstein(p)
    leaves, depth = verify(deg, box)
    print("angular mass", c)
    print("Bernstein degrees", deg, "scale", scale)
    print("nonnegative boxes", leaves, "maximum depth", depth)


if __name__ == "__main__":
    main()
