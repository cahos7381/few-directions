"""Check the two polynomial witnesses and single-tail bounds with fractions.

Only decimal display uses rounding. All tests use rational arithmetic.
"""
from decimal import Decimal, localcontext
from fractions import Fraction as Q


def coefficient(j):
    return Q(2**(j-2), j * (j-1) * (2**(j-1)-1))


def poly(x, n):
    return sum(coefficient(j)*x**j for j in range(2, n+1))


def derivative(x, n):
    return sum(j*coefficient(j)*x**(j-1) for j in range(2, n+1))


def display(x):
    with localcontext() as context:
        context.prec = 21
        return str(Decimal(x.numerator)/Decimal(x.denominator))


def lower(n, b, t, x, H):
    # B_n(a) = P_n(a) - 2P_n(a/2). Its differential residual is -a^n/(2n).
    B = {j: coefficient(j)*(1-Q(1, 2)**(j-1)) for j in range(2,n+1)}
    for i in range(n+1):
        assert ((i+1)*B.get(i+1, 0)+(1-i)*B.get(i, 0)-Q(i==1, 2)
                == (-Q(1, 2*n) if i==n else 0))
    assert 0 < b < 1 and b+(1-b)/5 <= Q(5, 8)
    assert 0 < 2*t-(1-b) < t < 1-b and 2*t*t <= (1-b)**2
    assert 0 < x < 1 and t+H > 0
    # Use tangents for powers above two, then complete the square.
    required = b*x-poly(x,n)+(b-derivative(x,n))**2/2
    assert required <= H
    ratio = (b-Q(1,2)+2*t)/(t+H)
    print(f"degree {n}, cap slack {display(H-required)}")
    print(f"  {ratio} = {display(ratio)}")
    return ratio


def check_upper(R, v, x, Y):
    # H >= b*x-Y. The residual at this fixed x is affine in b.
    assert 0 < R < 2 and 0 <= x <= 1
    assert v > 0 and 2*v*v >= 1
    assert (2-R)*v + R*Y < Q(1,2)
    assert Q(1,2)+R*Y < R*x


def main():
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled.")
    old = lower(6, Q(13,25), Q(1697,5000), Q(7,16), Q(12021,100000))
    new = lower(30, Q(833,1600), Q("0.3389693132313"),
                Q("0.434709676"), Q("0.12042341650162"))
    assert old == Q(69880,45961)
    assert new == Q(17464090661565,11484818243323)
    assert old < Q("1.5206") < new
    x6 = Q("0.43467833516173")
    check_upper(Q("1.520449014841"), Q("0.70710678118655"), x6, poly(x6,6))
    upper = Q("1.52062403527531")
    x = Q("0.4347096910681466")
    Y = Q("0.10589731641074166")
    # For j >= 35 the coefficient is at most 1/(35*34).
    assert poly(x,34)+x**35/(35*34*(1-x)) <= Y
    check_upper(upper, Q("0.70710678118654753"), x, Y)
    assert 0 < upper-new < Q(28, 10**15)
    print(f"improvement {display(new-old)}")
    print(f"upper bound minus degree-30 witness {display(upper-new)}")
    print("All exact rational checks passed.")


if __name__ == "__main__":
    main()
