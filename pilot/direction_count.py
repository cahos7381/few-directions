"""Affine-class count from prescribed directions in the dense window.

The ordinary input is n N u_1 ... u_m. Each u means the *unoriented*
angle pi*u/N. Duplicate directions are ignored. For compressed input
use --labels h. In that case N and the residues specify the angles of
T = {(-u)^h : u in D} in full turns, where u denotes the doubled-angle
code and the direction set is the full inverse image of T. The labels
must be aperiodic.

Examples
    python pilot/direction_count.py 7 7 0 1 2 3 4 5 6
    python pilot/direction_count.py 63 18 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 --labels 7
    python pilot/direction_count.py --test

The 'scope' field distinguishes the unconditional theorem on arbitrary
planar realizations from the count of the constructed families alone.
It is never necessary to enumerate all points in a large lift.
"""
from argparse import ArgumentParser
from itertools import combinations, combinations_with_replacement
from math import comb, factorial, gcd, isqrt, prod
import json

from critical_count import count, primitive, rigid
from critical_spectrum import (anti, divisors, phi, reflection_subsets,
                               reflective, rows, witness)


def threshold(d):
    j = factorial(6)
    L = j*j*prod(p for p in range(2, j+1)
                 if all(p % b for b in range(2, isqrt(p)+1)))
    C = 8*(76*L + 2*L*L + 900)
    return max(2000, (2*d)**3*C+1)


def normalize(N, angles):
    if type(N) is not int or N <= 0:
        raise ValueError("positive integral modulus required")
    values = tuple(angles)
    if not values or any(type(x) is not int for x in values):
        raise ValueError("expected a nonempty list of integer residues")
    return {x % N for x in values}


def labels(N, angles):
    D = normalize(N, angles)
    a = next(iter(D))
    h = sum(all((x+b-a) % N in D for x in D) for b in D)
    q = 2*N//h
    T = {(2*x+N) % q for x in D}
    assert h*len(T) == len(D) and rigid(T, q)
    return h, q, T


def burnside(k, h, n):
    # Use the complement when it is smaller, including the full sample.
    size = k*h
    b = min(n, size-n)
    if b < 0:
        return 0, 0
    if b == 0:
        return 1, 1
    rot = sum(phi(d)*comb(size//d, b//d) for d in divisors(gcd(h, b)))
    def B(f):
        return reflection_subsets(size, b, f)
    if k % 2 == 0:
        ref = h*B(0)
    elif h % 2:
        ref = h*B(1)
    else:
        ref = (h//2)*(B(0)+B(2))
    assert rot % h == (rot+ref) % (2*h) == 0
    return rot//h, (rot+ref)//(2*h)


def evaluate(n, N, angles, lift=None):
    if type(n) is not int or n < 1:
        raise ValueError("positive integral point count required")
    if lift is None:
        h, q, T = labels(N, angles)
    else:
        h, q, T = lift, N, normalize(N, angles)
        if type(h) is not int or h <= 0 or not rigid(T, q):
            raise ValueError("need a positive lift order and aperiodic labels")
    d = len(T)
    m = h*d
    if 2*n < m+7:
        raise ValueError("outside the dense window (m+7 <= 2n)")
    ans = dict(points=n, directions=m, h=h, orbits=d,
               scope="all planar sets" if n >= threshold(d) else "constructed families only",
               circle=0, centred=0, total=0)
    if d % 2 == 0:
        return dict(ans, reason="even number of orbits")
    k = (d+1)//2
    if n > k*h+1:
        return dict(ans, reason="insufficient capacity")
    a = next(iter(T))
    grid = all(2*k*(x-a) % q == 0 for x in T)
    p = count(T, q)
    mirror = reflective(T, q)
    ans.update(rank=k, roots=p, mirror=mirror, one_hole=grid)
    if not p:
        return dict(ans, reason="no critical root")
    if not grid and n == k*h+1:
        return dict(ans, reason="centre unavailable")
    W, L = burnside(k, h, n)
    if grid:
        A = anti(k)
        assert p == primitive(k)
        ans["circle"] = (p-A)*W//4+A*L//2
        if k % 2 == 0 and h % 2:
            ans["centred"] = A*burnside(k, h, n-1)[1]//2
    elif mirror and p == 2:
        ans["circle"] = L
    else:
        ans["circle"] = p*W//(4 if mirror else 2)
    ans["total"] = ans["circle"] + ans["centred"]
    return ans


def canonical(Y, M):
    # Circular gaps up to dihedral symmetry.
    A = sorted(Y)
    gaps = tuple(y-x for x, y in zip(A, A[1:]+[A[0]+M]))
    return min(g[i:]+g[:i] for g in (gaps, gaps[::-1]) for i in range(len(g)))


def direct_roots(T, N):
    k = (len(T)+1)//2
    for bit in [0, 1]:
        for X in combinations(range(N), k):
            if {(x+y+bit) % N for x, y in combinations_with_replacement(X, 2)} == T:
                yield {2*x+bit for x in X}


def expand(T, N, h):
    # Work modulo 2Nh, representing full turns. A chord xy has code -xy.
    return {(2*t+2*N*i+N*h) % (2*N*h) for t in T for i in range(h)}


def check_samples(Xs, T, N, h, n):
    M = 2*N*h
    D = expand(T, N, h)
    basic = evaluate(n, M, D)
    compressed = evaluate(n, N, T, h)
    assert basic == compressed
    checked = 0
    actual = []
    for centre in (0, 1):
        keys = set()
        for X in Xs:
            Z = {x+2*N*j for x in X for j in range(h)}
            for gone in combinations(Z, len(Z)-(n-centre)) if len(Z) >= n-centre else []:
                S = Z.difference(gone)
                if centre and any((x+M//2) % M in S for x in S):
                    continue
                seen = {(x+y+M//2) % M for x, y in combinations(S, 2)}
                if centre:
                    seen |= {2*x % M for x in S}
                checked += 1
                if seen == D:
                    keys.add(canonical(S, M))
        actual.append(len(keys))
    assert actual == [basic["circle"], basic["centred"]], (actual, basic)
    return checked


def verify():
    samples = cases = 0
    for k in range(1, 7):
        for key in rows(k):
            N, T = witness(k, key)
            Xs = list(direct_roots(T, N))
            assert len(Xs) == key[0]
            for h, ds in [(5, [-1]), (7, [-1, 0]), (8, [0]), (9, [-1, 0, 1]),
                          (10, [1]), (11, [2] if k <= 4 else [])]:
                for d in ds:
                    samples += check_samples(Xs, T, N, h, k*h-d)
                    cases += 1
    assert evaluate(100, 4, [0, 1], 10)["total"] == 0
    assert evaluate(21, 8, [0, 1, 3, 5, 7], 7)["total"] == 0
    h = threshold(17)+1
    for key in rows(9):
        N, T = witness(9, key)
        result = evaluate(9*h, N, T, h)
        assert result["scope"] == "all planar sets"
    assert {evaluate(9*h, *witness(9, key), h)["total"] for key in rows(9)} == {1, 2, 3, 133}
    print(dict(cases=cases, configurations=samples, large_lifts=len(rows(9))))


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("n", type=int, nargs="?")
    cli.add_argument("N", type=int, nargs="?")
    cli.add_argument("angles", nargs="*", type=int)
    cli.add_argument("--labels", type=int, metavar="H")
    cli.add_argument("--test", action="store_true")
    args = cli.parse_args()
    if args.test:
        verify()
    else:
        try:
            print(json.dumps(evaluate(args.n, args.N, args.angles, args.labels), indent=2))
        except ValueError as err:
            cli.error(str(err))

