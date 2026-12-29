"""Exact checks for Paper II. Run with Python 3.10 or later, without -O.

The small-budget checks compare arithmetic descriptions. Only the ellipse
version of Theorem 4.1 is asserted at these sizes. The examples neither
estimate the asymptotic limits nor test the threshold for the convex case.
"""
from fractions import Fraction
from itertools import combinations
from math import gcd, prod


def primes(n):
    """Distinct prime divisors of a positive integer."""
    p = 2
    while p*p <= n:
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        yield n


def phi(n):
    result = n
    for p in primes(n):
        result = result // p * (p-1)
    return result


def windows(n, budget):
    """Equation (4.1), with integer endpoints and index j."""
    assert n <= budget < 2*n
    for j in range(1, n // (2*n-budget) + 1):
        lo, hi = (n+j-1) // j, budget // (2*j-1)
        if lo <= hi:
            yield j, lo, hi


def orders(n, budget):
    return {h for _, lo, hi in windows(n, budget) for h in range(lo, hi+1)}


def check_orders():
    budgets = transitions = 0
    for h in range(1, 501):
        assert phi(h) == sum(gcd(i, h) == 1 for i in range(1, h+1))
    for n in range(5, 251):
        for m in range(n, 2*n-4):
            # For each proposed order, the cheapest j is ceil(n/h).
            direct = {h for h in range(1, m+1) if (2*((n+h-1)//h)-1)*h <= m}
            assert orders(n, m) == direct and n in direct and min(direct) >= 2*n-m
            budgets += 1
        for q in range(2, n+2):
            m = (2*q-1)*n // q
            new = [w for w in windows(n, m) if w[0] >= q]
            assert new == ([(q, n//q, n//q)] if n % q == 0 else [])
            transitions += 1
    table = [(h, phi(h)) for h in sorted(orders(17, 21))]
    assert table == [(17, 16), (18, 6), (19, 18), (20, 8), (21, 12)]
    print(f"{budgets} budgets with 5 <= n <= 250 and n <= M <= 2n-5")
    print(f"{transitions} tests for the single new order at a jump")
    print("Ellipse example (n,M) = (17,21). Pairs (h,phi(h))", table)
    for s in range(1, 20001):
        t = 8*(s//3) if s % 2 and s % 3 == 0 else 3*s
        assert 2*s < t <= 3*s and phi(t) <= phi(4*s)
    assert phi(36)//2 == 6 and phi(24)//2 == 4 and 24 in orders(19, 27)
    print("20000 centre replacements from Lemma 7.2, including the order-9 example")


def check_progressions():
    # All heights are relative to A = exp(-gamma)/2 as in the paper.
    for q, Q, b, low, high in [
        (2, 1, 0, "1/2", "1"), (2, 3, 1, "3/4", "1"), (2, 2, 1, "1", "1"),
        (3, 1, 0, "1/3", "1/2"), (3, 5, 1, "5/12", "1/2"), (3, 3, 1, "1/2", "1/2")
    ]:
        E = prod(p for p in primes(Q) if b % p)
        hi = Fraction(1, q-1)
        lo = min(hi, Fraction(E, q*phi(E)))
        assert (lo, hi) == (Fraction(low), Fraction(high))
        print(f"q={q}, t={b} mod {Q}, E={E}, relative interval [{lo}, {hi}]")


def fixed_minimum(n, traces):
    """Section 8. The input is the finite set of admissible orders h >= 4."""
    savings = [3]
    if n % 2 == 0:
        savings.append(4)
    for h in traces:
        residue = (2*n+h) % (2*h)
        if 4 <= residue <= h:
            savings.append(residue)
        if residue == 2 and h % 2 == 0 and any(p > 2 for p in primes(h)):
            savings.append(4)
    return 2*n - max(savings)


def lattice_points(n):
    """Multiply by (1+4i sqrt(3))/7, then clear all denominators together."""
    if n % 6 in (0, 5):
        layer = [(2, 0), (1, 1), (-1, 1), (-2, 0), (-1, -1), (1, -1)]
    elif n % 2 == 0:
        layer = [(2, 0), (-2, 0)]
    else:
        layer = [(2, 0)]
    k = (n+len(layer)-1) // len(layer)
    points = []
    a, b = 1, 0
    for j in range(k):
        r = 7**(k-j-1)
        points.extend((r*(a*x-3*b*y), r*(a*y+b*x)) for x, y in layer)
        a, b = a-12*b, 4*a+b
    assert len(points) == len(set(points))
    assert all(x*x+3*y*y == 4*7**(2*k-2) for x, y in points)
    return points[:n]


def directions(points):
    used = {}
    for i, (x, y) in enumerate(points):
        for j, (u, v) in enumerate(points[:i]):
            dx, dy = x-u, y-v
            g = gcd(dx, dy)
            if dx < 0 or (dx == 0 and dy < 0):
                g = -g
            key = dx//g, dy//g
            ends = used.setdefault(key, set())
            assert i not in ends and j not in ends, "collinear triple"
            ends.update((i, j))
    return len(used)


def check_fixed_fields():
    for n in range(3, 121):
        expected = 2*n - (6, 3, 4, 3, 4, 4)[n % 6]
        assert fixed_minimum(n, (4, 6)) == expected
        assert directions(lattice_points(n)) == expected
    print("118 lattice witnesses, n = 3 through 120, all six residue classes")
    # Rule (iii) at h = 12, e = 3 and ell = 4. Products add exponents.
    indices = {0, 4, 6, 10, 1, 5, 9}
    products = {(a+b) % 12 for a, b in combinations(indices, 2)}
    assert set(range(12)) - products == {0, 8}
    assert fixed_minimum(7, (4, 6, 12)) == len(products) == 10
    assert fixed_minimum(7, (4, 6)) == 11
    print("Two missing products at n = 7, giving 10 directions over Q(sqrt(3))")
    assert [h for h in range(4, 33) if 4 % phi(h) == 0] == [4, 5, 6, 8, 10, 12]
    for j in range(100):
        for r, savings in [(7, (3, 6, 4)), (12, (6, 6, 12))]:
            n = r+24*j
            fields = ((4, 6), (4, 6, 8), (4, 6, 12))
            assert tuple(2*n-fixed_minimum(n, H) for H in fields) == savings
    print("200 checks of the quadratic-field comparison modulo 24")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so all assertions are checked.")
    check_orders()
    check_progressions()
    check_fixed_fields()
