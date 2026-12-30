"""Exact checks specific to the eleven-point paper, Python 3.10+.

Run without -O. Pure rational arithmetic. Apache-2.0, Few Directions Project.
The symbolic calculations also check the factors printed in Appendix A.
The small-order enumerations illustrate, but cannot establish, the global gap.
"""
from collections import Counter
from fractions import Fraction as Q
from math import gcd
from certificates import Poly, x, phi, certify

MATRIX = (
    [0, 4, 10, 14, 18, 20, 26, 28, 32, 36, 42, 46, 23, 53],
    [0, 2, 6, 10, 16, 20, 34, 38, 44, 48, 52, 54, 27, 57],
)


def unpaired():
    # The coefficient at index 10 is -omega^2.
    powers = [(x**k).mod(phi) for k in range(60)]
    def w(k):
        return powers[k % 60]
    matches = [(i, j) for i in range(60) for j in range(60)
               if w(20+i+j)+w(8+j)+w(22+j)+w(10+j)
               == w(8+i)+w(22+i)+w(20+i)+w(10)]
    assert sorted(zip(*MATRIX)) == matches
    print("Unpaired graph in order 60", matches)
    for row in MATRIX:
        assert sum((i+30) % 60 in row for i in row) == 2
    for h in range(1, 121):
        n = sum(i*h % 60 == j*h % 60 == 0 for i, j in matches)
        if h % 60 == 0:
            assert n == 14
        elif h % 30 == 0:
            assert n == 12
        else:
            assert n < 8
    return matches


def panels():
    # Only gcd(h,60) matters for partitioning a list into equal powers.
    divs = [d for d in range(1, 61) if 60 % d == 0]
    models = [certify(i) for i in range(5)]
    assert sum(a % 4 == 0 for a in models[0]) == 7
    for A, schedule in zip(models, [
        [(0,2), (4,6), (12,38), (16,30), (22,48), (44,58), (54,56)],
        [(0,1), (3,5), (7,21), (11,49), (30,59), (39,53), (55,57)]
    ]):
        assert set(A) == {a for pair in schedule for a in pair}
        assert all(gcd(b-a, 60) <= 2 for a, b in schedule)
    tests = 0
    graphs = [list(a.items()) for a in models]+[unpaired()]
    for pairs in graphs:
        for h in divs:
            for k in divs:
                counts = Counter((i*h % 60, j*k % 60) for i, j in pairs)
                for size in counts.values():
                    tests += 1
                    if size >= 8:
                        assert h % 30 == k % 30 == 0
                        assert size in (12, 14)
                        assert size == 14 or h != 60 or k != 60
    print("Nonempty fibres in the two-coordinate tests", tests)


def traces():
    # An exact check inside the indicated order, using cyclotomic reduction.
    def divide(f, g):
        a = list(f)
        d = len(f)-len(g)
        result = [0]*(d+1)
        for i in reversed(range(d+1)):
            t = result[i] = a[i+len(g)-1]
            for j, v in enumerate(g):
                a[i+j] -= t*v
        assert not any(a)
        return Poly(result)
    def cyclotomic(n):
        d = {1: x-1}
        for k in range(2, n+1):
            if n % k == 0:
                f = x**k-1
                for i, g in d.items():
                    if k % i == 0:
                        f = divide(f, g)
                d[k] = f
        return d[n]

    N = 0
    for q in range(3, 25):
        n = 6*q
        p = cyclotomic(n)
        powers = [Poly(1)]
        for j in range(1, n):
            powers.append((x*powers[-1]).mod(p))
        rhs = [powers[1]+powers[-1]+powers[(k+1) % n]+powers[k-1] for k in range(n)]
        pairs = {(i,j) for i in range(n) for j in range(n)
                 if powers[i]+powers[j] == rhs[(i+j) % n]}
        N += n*n
        sample = [(0,3*q), (1,3*q-3), (n-1,3*q+3), (q-1,q+1), (5*q-1,5*q+1)]
        assert all((i,j) in pairs and (j,i) in pairs for i,j in sample)
        assert len(pairs) == (14 if q == 10 else 10)
    print("Trace family, 3 <= q <= 24, ordered pairs tested", N)


def sextic_elimination():
    # L(B,U) and the two norms of Section A.3.7.
    def E(t):
        return 3*t**7-47*t**6+295*t**5-839*t**4+1239*t**3-988*t**2+400*t-64
    def K(t):
        return 3*t**7+4*t**6+3*t**5-2*t**4-96*t**3-209*t**2+54*t+311

    # Polynomial identities are tested at more points than their degrees.
    # Each reduction for a fixed scalar b is performed over the rationals.
    for b in range(1, 41):
        u = x
        V = Poly([Q(1,2)])*(u**2+2*b*u-b*b+8*b-8)
        F = b**5*((u**2)*V**2-(u**4-6*u**2+4)*V-2*u**2)
        r = F.mod(u**2-Poly([Q(b*b-6*b+4,b)])*u-2)
        a, c = (list(r)+[0,0])[:2]
        assert b*a*a+(b*b-6*b+4)*a*c-2*b*c*c == 4*b**5*(b-1)**3*(b-4)**3*E(b)
        r = E(x).mod(x**2-(b+6)*x+4)
        c, d = (list(r)+[0,0])[:2]
        assert c*c+(b+6)*c*d+4*d*d == -64*K(b)
    f = 4*x**13+8*x**12+5*x**10+3*x**9+5*x**8+x**7+6*x**5+x**4+9*x**3+6*x**2+5*x+4
    g = 7*x**6+5*x**5+8*x**4+9*x**3+6*x**2+10
    assert all(c % 11 == 0 for c in f*K(x)+g*K(x**2-2)-1)
    print("Two elimination identities and the Bezout certificate mod 11 passed.")


class Cyclo3(tuple):
    """a + b w in Q[w]/(1+w+w^2)."""
    def __new__(cls, a, b=0):
        if isinstance(a, cls):
            return a
        return tuple.__new__(cls, (Q(a), Q(b)))

    def __add__(self, other):
        a, b = self
        c, d = Cyclo3(other)
        return Cyclo3(a+c, b+d)

    __radd__ = __add__

    def __neg__(self):
        return Cyclo3(-self[0], -self[1])

    def __sub__(self, other):
        return self + (-Cyclo3(other))

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        a, b = self
        c, d = Cyclo3(other)
        return Cyclo3(a*c-b*d, a*d+b*c-b*d)

    __rmul__ = __mul__

    def __pow__(self, k):
        assert k >= 0
        r = Cyclo3(1)
        for _ in range(k):
            r = r*self
        return r


def projective_factors():
    # In the four-term set, b0+c0 is the second elementary
    # symmetric function and b0-c0=K-1-(e+f)S.
    from itertools import combinations
    def ABC(kind, t, w):
        if kind == 1:
            U = [t, w*t**-1, w*t, w**2*t**-1]
            e, f = t, w*t**-1
        else:
            U = [t, t**3, w*t**-3, w**2*t**-3]
            e, f = w*t**-1, w**2*t**-1
        A = sum(U)
        K = U[0]*U[1]*U[2]*U[3]
        C = sum(a*b*c for a,b,c in combinations(U,3))
        I = sum(a*b for a,b in combinations(U,2))
        J = K-1-(e+f)*(A+e+f)
        return A, (I+J)*Q(1,2), (I-J)*Q(1,2), C, K
    def D(kind, t, w):
        a, b, c, d, k = ABC(kind, t, w)
        A, B, C, D, K = ABC(kind, t*t, w*w)
        return (d**2-4*c*k)*(A*C-D)-(a**2-4*b)*(B*D-K*A)
    def ND(t, w):
        return (-t**3-(2*w+1)*t**2+t+w, -t+(2*w+1)*t**2+t**3-(w+1)*t**4)
    w = Cyclo3(0,1)
    assert w*w+w+1 == Cyclo3(0)
    for k in range(1, 101):
        t = Q(k)
        assert D(1,t,w) == (w-1)*t**-8*(t**6-1)*(t**2-w)*(t**4+w**2)*(t**4+3*w*t**2+w**2)
        assert D(2,t,w) == Cyclo3(t**-26*(t**40-t**32+t**24-t**16+t**8-1))
        a, b = ND(t,w)
        c, d = ND(t*t,w*w)
        lhs = (t-w)*(c*b**2-d*a**2)
        rhs = -2*w*t**2*(t-1)**2*(t-w**2)**2*(t+1)*(t**3-w**2)*(t**5-w**2)
        assert lhs == rhs
    print("The factorizations in A.6.2 and A.7.2 passed at 100 distinct nonzero rational arguments.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Please run without -O.")
    panels()
    traces()
    sextic_elimination()
    projective_factors()
