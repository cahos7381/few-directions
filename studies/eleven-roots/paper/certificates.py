"""Exact auxiliary checks for the paper. Pure Python 3.10+, Apache-2.0.

These checks complement the Lean proof. No computer algebra package is needed.
The vector entries in polynomials are in ascending order of exponent.
"""
from itertools import permutations
from math import gcd
from pathlib import Path
import re


class Poly(tuple):
    def __new__(cls, entries):
        a = list(entries) if not isinstance(entries, int) else [entries]
        while a and not a[-1]:
            a.pop()
        return tuple.__new__(cls, a)

    def __add__(self, other):
        other = Poly(other)
        a = [0] * max(len(self), len(other))
        for v in (self, other):
            for i, n in enumerate(v):
                a[i] += n
        return Poly(a)

    __radd__ = __add__

    def __neg__(self):
        return Poly(-i for i in self)

    def __sub__(self, other):
        return self + (-Poly(other))

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        other = Poly(other)
        a = [0] * (len(self) + len(other))
        for i, n in enumerate(self):
            for j, m in enumerate(other):
                a[i+j] += n*m
        return Poly(a)

    __rmul__ = __mul__

    def __pow__(self, k):
        assert k >= 0
        r = Poly(1)
        for _ in range(k):
            r *= self
        return r

    def mod(self, b, p=None):
        a = list(self)
        assert b and (p or b[-1] == 1)
        while len(a) >= len(b):
            u = a[-1] if not p else a[-1] * pow(b[-1], -1, p) % p
            for i, n in enumerate(b):
                a[len(a)-len(b)+i] -= n*u
            v = a.pop()
            assert not (v % p if p else v)
        return Poly(v % p if p else v for v in a)


x = Poly([0, 1])
phi = x**16 + x**14 - x**10 - x**8 - x**6 + x**2 + 1


def coprime(a, b):
    assert a[-1] % 5 and b[-1] % 5
    chain = []
    while b:
        a, b = b, a.mod(b, 5)
        if b:
            chain.append(tuple(b))
    assert len(a) == 1
    return chain


def elimination():
    n, m = x**2 - 2*x - 1, 2 - 4*x
    f = 3*x**4 - 10*x**3 - 2*x**2 + 6*x - 1
    g = 3*n**4 - 10*n**3*m - 2*n**2*m**2 + 6*n*m**3 - m**4
    a = 32*x**2*m*(n**2-2*n*m-m**2)
    b = -((x**2+2*x+3)*m+2*n)**2 + 16*x**2*(n+m)**2 + 32*x**2*m**2
    assert a+(2*m-4*n)*b == 128*(2*x-1)*n*f
    print("First Euclidean chain mod 5", coprime(g, f))

    def s(t):
        return 2*(2*t**2+t-1)

    def p(t):
        return 4*t**2+t-3

    def q(t):
        return 32*t**6-16*t**5-48*t**4+26*t**3+16*t**2-10*t+1

    d = 2*x**2-1
    h = 16*x**4 - 8*x**3 - 16*x**2 + 8*x + 1
    m = -s(x)**3 + 4*s(x)*(p(x)+1)-s(d)*s(x)
    n = -p(x)*s(x)**2+2*(p(x)+1)**2-s(d)*(p(x)+1)+p(d)
    assert 2*n**2-s(x)*n*m+p(x)*m**2 == 32*(x+1)**2*h*q(x)
    print("Second Euclidean chain mod 5", coprime(q(d), q(x)))
    u = x**2+1
    phi15 = x**8-x**7+x**5-x**4+x**3-x+1
    assert u**4-x*u**3-4*x**2*u**2+4*x**3*u+x**4 == phi15
    assert not (x**60-1).mod(phi)


PAIRS = [
    [(0, 30), (2, 38), (4, 44), (6, 48), (12, 54), (16, 56), (22, 58)],
    [(0, 30), (59, 21), (1, 39), (3, 49), (5, 53), (7, 55), (11, 57)],
]
PHASES = [1, 1, 7, 11, 13]


def certify(i):
    k = PHASES[i]
    a, b = (12, 18) if not i else (11, 19)
    r = (x**(a*k % 60) - x**(b*k % 60)).mod(phi)
    assert r and (r**2-1).mod(phi)
    assert not (r-x**(-a*k % 60)+x**(-b*k % 60)).mod(phi)
    if not i:
        assert not (r**4-3*r**2+1).mod(phi)
    else:
        assert not (r**2-2+x**(8*k % 60)+x**(-8*k % 60)).mod(phi)
    f = {}
    for u, v in PAIRS[bool(i)]:
        u, v = u*k % 60, v*k % 60
        assert not (x**u+x**v-r*(1+x**(u+v))).mod(phi)
        assert u != v and u not in f and v not in f
        f[u], f[v] = v, u
    assert len(f) == 14 and all(-i % 60 in f for i in f)
    assert {i for i in f if (30+i) % 60 in f} == {0, 30}
    assert all({(k+j) % 60 for k in f} != set(f) for j in range(1, 60))
    return f


def cross(a, b, c, d):
    return (a-c)*(b-d)*pow((a-d)*(b-c), -1, 61) % 61


def signatures(f):
    a = sorted(f)
    v = [pow(2, k, 61) for k in a]
    total = sum(cross(*u)**2 for u in permutations(v, 4)) % 61
    t = [None if d == v[0] else cross(v[0], v[1], v[2], d) for d in v]
    actions = set()
    for x0, x1, x2 in permutations(v, 3):
        lookup = {None if y == x0 else cross(x0, x1, x2, y): a[i]
                  for i, y in enumerate(v)}
        assert len(lookup) == 14
        if all(y in lookup for y in t):
            actions.add(tuple(lookup[y] for y in t))
    assert actions == {tuple(g(j, sign) for j in a)
                       for g in [lambda j, s: s*j % 60, lambda j, s: s*f[j] % 60]
                       for sign in [1, -1]}
    return total, len(actions)


def deletion_checks(models):
    labels = [set(f) for f in models]
    row = lambda i, k: {(a+k) % 60 for a in labels[i]}
    maxima = [[max(len(row(i, k) & b) for k in range(int(i == j), 60))
               for j, b in enumerate(labels)] for i in range(5)]
    assert maxima == [[8,9,9,9,9], [9,8,9,8,9], [9,9,8,9,8],
                      [9,8,9,8,9], [9,9,8,9,8]]
    assert len(row(0, 1) & labels[1]) == 9
    print("Largest proper overlaps", maxima)
    fu1 = [0,1,2,3,4,5,6,9,11,14,18,22,25,27]
    fu2 = [0,1,2,4,6,8,12,22,31,40,50,54,56,58]
    assert {(2*a-6) % 60 for a in fu1} == labels[0]
    assert all({(q*(a-1)) % 60 for a in fu2} == labels[i]
               for i, q in enumerate(PHASES) if i)

    def orbit(f, a):
        return {a, -a % 60, f[a], -f[a] % 60}

    reps = [[0,2,4,6]] + [[0, q, 3*q % 60, 5*q % 60] for q in PHASES[1:]]
    blocks = [[orbit(f, a) for a in s] for f, s in zip(models, reps)]
    for i, lab in enumerate(labels):
        assert set().union(*blocks[i]) == lab
        assert [len(b) for b in blocks[i]] == [2, 4, 4, 4]
        for a in lab:
            assert any((a+d*b-(d+1)*c) % 60 == 0
                       for b,c in permutations(lab-{a}, 2) for d in (1,5))
    print("Deletion orbits", [[sorted(b) for b in t] for t in blocks])

    for i, lab in enumerate(labels):
        reached = set()
        for k in range(60):
            if gcd(k, 60) != 1:
                continue
            if i:
                r = k*PHASES[i] % 60
                j = 1 + PHASES[1:].index(min(r % 30, -r % 30))
                t = 30 if 15 < r < 45 else 0
            else:
                j, t = 0, (30 if k % 5 in (2,3) else 0)

            def image(a):
                return (k*a+t) % 60

            assert set(map(image, lab)) == labels[j]
            for l, a in enumerate(reps[i]):
                m = 3-l if i == 0 and t and l in (1,2) else l
                assert image(a) in blocks[j][m]
            reached.add(j)
        assert reached == ({0} if i == 0 else {1,2,3,4})
    print("Five projective classes, two semilinear classes at size 14.")
    print("Twenty projective classes, seven semilinear classes at size 13.")


def ten_points(models):
    """A triple certificate for all projective copies over the complex numbers."""
    p = 181
    assert all(p%d for d in range(2,14))
    assert pow(6,60,p) == 1 and all(pow(6,d,p) != 1 for d in (12,20,30))
    w = [pow(6,k,p) for k in range(60)]

    def signature(L, T):
        a,b,c = (w[k] for k in T)
        rho = (a-c)*pow(b-c,-1,p) % p
        out = {p if t == T[0] else rho*(b-w[t])*pow(a-w[t],-1,p) % p for t in L}
        assert len(out) == 14
        return out

    tests = []
    for i,f in enumerate(models):
        pins = [2,4,6] if i == 0 else [k*PHASES[i] % 60 for k in [1,3,5]]
        for a in pins:
            c = f[a]
            T = (a,-a%60,c)
            allowed = {(x,-x%60,f[x]) for x in (a,-a%60,c,-c%60)}
            tests.append((i,signature(f,T),allowed))
    n = k = 0
    for j,f in enumerate(models):
        for U in permutations(f,3):
            Y = signature(f,U)
            for i,X,allowed in tests:
                n += 1
                d = len(X & Y)
                if d >= 10:
                    assert d == 14
                    k += 1
                assert (d >= 10) == (i == j and U in allowed)
    assert (n,k)==(163800,60)
    print("Mod 181 triple comparisons",n,"with at least ten matches",k)


def orbit_totals(models):
    from itertools import combinations
    from collections import Counter
    counts = [[0]*5 for _ in range(2)]
    for i,f in enumerate(models):
        L = sorted(f)
        def actions(k,t):
            for swap,neg in [(False,1),(False,-1),(True,1),(True,-1)]:
                yield tuple(neg*(f[a] if swap else a)%60 for a in ((k*b+t)%60 for b in L))
        G0 = set(actions(1,0))
        G1 = {p for k in range(60) if gcd(k,60)==1 for t in [0,30]
              if all((k*a+t)%60 in f for a in f) for p in actions(k,t)}
        for j,G in enumerate([G0,G1]):
            if j==1 and i>1:
                continue
            assert len(G)==(4 if j==0 else (16 if i==0 else 8))
            def cycles(p):
                s, r = set(L), []
                while s:
                    k=min(s)
                    m=0
                    while k in s:
                        s.remove(k)
                        m+=1
                        k=p[L.index(k)]
                    r.append(m)
                return tuple(sorted(r))
            times=Counter(map(cycles,G))
            scores=[]
            for k in range(5):
                scores.append(len({min(tuple(sorted(p[a] for a in c)) for p in G)
                           for c in combinations(range(14),k)}))
            counts[j] = [a+b for a,b in zip(counts[j],scores)]
            print("Model",i,"type",j,"cycles",dict(times),"counts",scores)
    assert counts == [[5,20,140,470,1330],[2,7,37,111,292]]
    print("Totals by number of deletions", counts)


def main():
    if not __debug__:
        raise RuntimeError("Run this check without -O")
    elimination()
    assert pow(2, 60, 61) == 1 and all(pow(2, d, 61) != 1 for d in (12, 20, 30))
    assert {min(u % 30, -u % 30) for u in range(60) if gcd(u, 60) == 1} == set(PHASES)
    models = [certify(i) for i in range(5)]
    labels = [sorted(f) for f in models]
    words = (Path(__file__).resolve().parents[1] / "Fourteen" / "Words.lean").read_text("utf8")
    assert labels == [list(map(int, s.split(","))) for s in re.findall(r"\{([0-9,]+)\}", words)]
    for i, f in enumerate(models):
        print("Model", i, "labels", labels[i], "invariant and stabilizer size", signatures(f))
    assert [signatures(f)[0] for f in models] == [57, 0, 50, 54, 18]
    deletion_checks(models)
    ten_points(models)
    orbit_totals(models)
    print("All exact checks passed.")


if __name__ == "__main__":
    main()
