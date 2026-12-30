"""Count critical square roots of a finite, aperiodic circle support.

Usage:
    python pilot/critical_count.py 9 0 1 2 4 5 7 8 --trace
    python pilot/critical_count.py --check 17

Input angles are residues modulo N. A root is any k-element subset of
the *whole circle* with sumset T, including diagonal sums. The number
of possible input denominators is unrestricted. The fast path needs
only integer arithmetic and does not construct candidate roots.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from math import gcd
import json


def rigid(T, N):
    # Every translational symmetry must send a fixed element into T.
    a = next(iter(T))
    return not any(all((x + b - a) % N in T for x in T)
                   for b in T if b != a)


@lru_cache(maxsize=None)
def primitive(k):
    """Binary words of exact period k, by their least positive period."""
    return 2**k - sum(primitive(d) for d in range(1, k) if k % d == 0)


def arc(S, N, min_order, endpoint=None):
    """Find one representation as an arc, possibly with prescribed end."""
    s = len(S)
    pairs = Counter((x-y) % N for x in S for y in S if x != y)
    for v, num in pairs.items():
        if num != s-1 or N // gcd(N, v) < min_order:
            continue
        start = next(x for x in S if (x-v) % N not in S)
        if endpoint is not None and endpoint != start:
            continue
        if all((start + i*v) % N in S for i in range(s)):
            return (start, v)
    return None


def nodes(T, N):
    """All permissible cuts. A full h-fibre forces h to divide N."""
    for h in range(2, (len(T)+1)//2):
        if N % h:
            continue
        fibres = defaultdict(set)
        for x in T:
            fibres[h*x % N].add(x)
        S = set(fibres)
        s = len(S)
        if s < 3 or s % 2 == 0 or len(T) <= (s-1)*h:
            continue
        partial = [z for z, V in fibres.items() if len(V) != h]
        if len(partial) != 1:
            continue
        z, = partial
        V = fibres[z]
        if len(V) % 2 == 0:
            continue
        if all(s*(y-z) % N == 0 for y in S):
            v = next(iter(V))
            D = {(v+i*(N//h)) % N for i in range(h)} - V
            if len(D) < 2:
                continue
            a = next(iter(D))
            if N // gcd(N, *(d-a for d in D)) != h:
                continue
            yield V, dict(test="full", h=h, z=z, size=s, multiplier=2**(s//2))
        elif (run := arc(S, N, s+1, z)):
            yield V, dict(test="arc", h=h, z=z, size=s, step=run[1], multiplier=1)


def count(angles, N, trace=None, check_cuts=False):
    """Return the exact number of roots, without identifying opposite sets."""
    if not isinstance(N, int) or N < 1:
        raise ValueError("positive integer modulus required")
    angles = tuple(angles)
    if not all(isinstance(x, int) for x in angles):
        raise TypeError("residues must be integers")
    T = {x % N for x in angles}
    if len(T) % 2 != 1 or not rigid(T, N):
        raise ValueError("support must have odd size and trivial stabilizer")
    log = [] if trace is None else trace
    mult = 1
    while True:
        d = len(T)
        k = (d+1)//2
        a = next(iter(T))
        if all(2*k*(x-a) % N == 0 for x in T):
            log.append(dict(test="one-hole", k=k, words=primitive(k)))
            return mult*primitive(k)
        if (run := arc(T, N, d+2)):
            log.append(dict(test="long arc", start=run[0], step=run[1], roots=2))
            return 2*mult
        it = nodes(T, N)
        node = next(it, None)
        if node is None:
            log.append(dict(test="no cut", roots=0))
            return 0
        V, cut = node
        if check_cuts:
            assert 3*len(V)+2 <= d and rigid(V, N)
            for W, other in it:
                assert count(V, N)*cut['multiplier'] == count(W, N)*other['multiplier']
        log.append(cut)
        mult *= cut['multiplier']
        T = V


def brute(N):
    # If all pair sums lie in H_N, doubling a point puts it in H_N
    # and subtracting sums puts all differences in H_N. Roots lie in
    # H_N or its translate by half a step. Count both translates.
    out = Counter()
    for k in range(1, (N+1)//2+1):
        for X in combinations(range(N), k):
            T = frozenset((x+y) % N for x, y in combinations_with_replacement(X, 2))
            if len(T) == 2*k-1:
                out[T] += 1
                out[frozenset((z+1) % N for z in T)] += 1
    return out


def exhaustive(limit):
    inputs = solved = roots = maxdepth = 0
    kinds = Counter()
    for N in range(1, limit+1):
        oracle = brute(N)
        for d in range(1, N+1, 2):
            for A in combinations(range(N), d):
                T = frozenset(A)
                if not rigid(T, N):
                    continue
                trace = []
                ans = count(T, N, trace, check_cuts=True)
                if oracle[T] != ans:
                    raise AssertionError((N, T, ans, oracle[T], trace))
                inputs += 1
                solved += int(ans > 0)
                roots += ans
                maxdepth = max(maxdepth, len(trace)-1)
                kinds[trace[0]["test"]] += 1
    print(dict(max_modulus=limit, supports=inputs, realizable=solved,
               roots=roots, max_depth=maxdepth, tests=dict(kinds)))


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("N", nargs="?", type=int)
    parser.add_argument("angles", nargs="*", type=int)
    parser.add_argument("--trace", action="store_true")
    parser.add_argument("--check", type=int, metavar="LIMIT")
    args = parser.parse_args()
    if args.check is not None:
        exhaustive(args.check)
    else:
        history = []
        print(count(args.angles, args.N, history))
        if args.trace:
            print(json.dumps(history, indent=2))

