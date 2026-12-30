"""Exact attainable critical multiplicities, with rational witnesses.

Examples
    python pilot/critical_spectrum.py 9
    python pilot/critical_spectrum.py 17 --h 13 --n 220 --witnesses
    python pilot/critical_spectrum.py --test 80

Ranks >= 3. An entry (p, reflective) counts sets of k points on the
unit circle whose full product set is the prescribed aperiodic support
of 2k-1 points. Order 0 allows arbitrary circle supports. Positive orders
restrict supports to rotations of the corresponding regular polygon.

The geometric interpretation assumes the full hypotheses of
jamison_direction_spectrum, in particular its large-sample condition.
At small h the program returns the integer formula for the lifted
circular families. It does not check the geometric large-sample condition.
"""
from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from math import comb, gcd
import json
from critical_count import primitive, count


@lru_cache(maxsize=None)
def rows(k, N=0, free=False):
    """Map attainable positive (count, symmetry) pairs to derivations."""
    if k < 1 or N < 0 or N == 1 or (free and not N):
        raise ValueError("invalid rank, ambient order or gap condition")
    out = {}
    if k == 1:
        if not free or N > 2:
            out[2, True] = ("single",)
        return out
    if N % (2*k) == 0 and (not free or N > 2*k):
        out[primitive(k), True] = ("one-hole",)
    if not N or N > 2*k:
        out.setdefault((2, True), ("long",))
    for h in range(2, k):
        r, e = divmod(k, h)
        width = (2*r+1)*h
        if not e or 2*e > h or N % h:
            continue
        if not N or width < N:
            for key in rows(e, h, False):
                out.setdefault((key[0], False), ("arc", h, key))
        if 2*e < h and N % width == 0 and (not free or width < N):
            for key in rows(e, h, True):
                out.setdefault((key[0] << r, key[1]), ("full", h, key))
    return out


def witness(k, key, N=0, free=False):
    """Return an integer modulus and support, rotated to omit zero."""
    rule, *extra = rows(k, N, free)[key]
    if rule == "single":
        return N or 2, {1}
    if rule == "one-hole":
        M = N or 2*k
        return M, set(range(M//(2*k), M, M//(2*k)))
    if rule == "long":
        return N or 2*k+1, set(range(1, 2*k))
    h, child = extra
    r, e = divmod(k, h)
    s = 2*r+1
    _, V = witness(e, child, h, rule == "full")
    M = N or h*(s if rule == "full" else s+1)
    q = M//h
    step = q//s if rule == "full" else 1
    T = {q*x for x in V} | {q*x+step*j for x in range(h) for j in range(1, s)}
    return M, T


def reflective(T, N):
    a = next(iter(T))
    return any(all((a+b-x) % N in T for x in T) for b in T)


def divisors(n):
    for d in range(1, n+1):
        if n % d == 0:
            yield d


@lru_cache(maxsize=None)
def anti(k):
    """Primitive roots of a one-hole support containing no opposite pair."""
    return 2**((k+1)//2) - sum(anti(k//d) for d in divisors(k) if d > 1 and d % 2)


@lru_cache(maxsize=None)
def phi(d):
    return sum(gcd(x, d) == 1 for x in range(1, d+1))


def reflection_subsets(size, n, fixed):
    """Size-n subsets invariant under one involution."""
    return sum(comb(fixed, i)*comb((size-fixed)//2, (n-i)//2)
               for i in range(min(n, fixed)+1) if (n-i) % 2 == 0)


@lru_cache(maxsize=None)
def moments(k, h, n):
    size = k*h
    rotations = sum(phi(d)*comb(size//d, n//d) for d in divisors(gcd(n, h)))
    def B(i):
        return reflection_subsets(size, n, i)
    if not k % 2:
        mirrors = h*B(0)
    elif h % 2:
        mirrors = h*B(1)
    else:
        mirrors = (h//2)*(B(0)+B(2))
    return rotations, mirrors


def planar(k, h, n, key):
    if not (3 <= k and h > 0 and (2*k-1)*h+7 <= 2*n <= 2*k*h):
        raise ValueError("window requires k>=3 and (2k-1)h+7 <= 2n <= 2kh")
    p, sym = key
    rot, ref = moments(k, h, n)
    if p == primitive(k):
        a = anti(k)
        total = p*rot + a*ref
        if k % 2 == 0 and h % 2 == 1:
            total += a*sum(moments(k, h, n-1))
    elif sym and p == 2:
        total = 2*(rot+ref)
    else:
        total = p*rot*(1 if sym else 2)
    assert total % (4*h) == 0
    return total//(4*h)


def verify(limit):
    """Rebuild every witness. Check by the independent forward algorithm."""
    stat = Counter()
    maxdepth = 0
    for k in range(3, limit+1):
        active = rows(k)
        assert (primitive(k), True) in active
        runner = max(p for p, _ in active if p != primitive(k))
        assert runner <= 2**(k//3+1)
        assert runner*2 < primitive(k)
        for key in active:
            N, T = witness(k, key)
            trace = []
            p = count(T, N, trace, check_cuts=True)
            assert 0 not in T and len(T) == 2*k-1
            assert (p, reflective(T, N)) == key, (k, key, N, sorted(T), trace)
            maxdepth = max(maxdepth, len(trace)-1)
            stat["witnesses"] += 1
        for h in (7, 8, 9, 14, 15):
            for d in range((h-7)//2+1):
                n = k*h-d
                scores = {key: planar(k, h, n, key) for key in active}
                grid = scores.pop((primitive(k), True))
                second = max(scores.values())
                assert second < grid
                turns = moments(k, h, n)[0]//h
                if k % 3 != 2 or k % 4 == 1:
                    if k <= 6:
                        factor = 2
                    elif k % 3 == 0:
                        factor = primitive(k//3)
                    elif k % 3 == 1:
                        factor = 2**(k//3)
                    else:
                        factor = 2**(k//4)
                    assert 2*second == turns*factor
                stat["samples"] += 1
    print(dict(limit=limit, max_depth=maxdepth, **stat))


def report(k, h, n, show):
    if k < 3:
        raise ValueError("rank must be >=3")
    for key in sorted(rows(k)):
        p, sym = key
        data = dict(roots=p, reflective=sym, rule=rows(k)[key][0])
        if h is not None:
            data["classes"] = planar(k, h, n if n is not None else k*h, key)
        if show:
            M, T = witness(k, key)
            data.update(modulus=M, residues=sorted(T))
        print(json.dumps(data))
    print("Zero always occurs. A witness is zero together with all odd residues modulo 4k-4.")


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("k", type=int, nargs="?")
    cli.add_argument("--h", type=int, help="lift order")
    cli.add_argument("--n", type=int, help="sample size, defaults to k*h")
    cli.add_argument("--witnesses", action="store_true", help="print a witness for each pair")
    cli.add_argument("--test", type=int, metavar="LIMIT")
    args = cli.parse_args()
    if args.test is not None:
        verify(args.test)
    elif args.k is None or (args.n is not None and args.h is None):
        cli.error("provide k and specify h whenever n is given")
    else:
        report(args.k, args.h, args.n, args.witnesses)

