"""Check the two diagrams and the equality family with integer arithmetic.

Represent a unit point of argument 2*pi*k/N by k modulo N. The direction
of a vector v is the unit complex number v/conjugate(v). For two distinct
unit points x,y this is -xy. A radius to x contributes x^2.
"""
from itertools import combinations


def count(h: int, centred: bool) -> tuple[int, int]:
    if h < 3 or (centred and h % 2 == 0):
        raise ValueError("Use h >= 3 and an odd order for the centred example.")
    N = 20 * h
    a = set(range(0, N, 20))
    shift = N // 4 if centred else 4
    b = {(i + shift) % N for i in a}
    assert len(a | b) == 2 * h
    rim = a | b
    # Distinct points on the circle never form a collinear triple.
    # A triple containing the centre would need an antipodal pair.
    if centred:
        assert all((x + N // 2) % N not in rim for x in rim)
    directions = {(x + y + N // 2) % N for x, y in combinations(rim, 2)}
    assert len(directions) == 3 * h
    if centred:
        radii = {(2 * x) % N for x in rim}
        assert radii <= directions
        directions |= radii
    n = len(rim) + int(centred)
    m = len(directions)
    if centred:
        assert 2 * m == 3 * (n - 1) and n % 4 == 3
    return n, m


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so the assertions are checked.")
    for centred in (False, True):
        n, m = count(7, centred)
        print(f"h = 7, centred = {centred}: {n} points, {m} directions")
    for h in range(3, 102, 2):
        count(h, True)
    print("Checked all 50 odd orders from 3 through 101.")
