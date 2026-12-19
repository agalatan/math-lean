"""Verify the finite-table localization argument in notes/EXTRACTION.md.

codex-8e3d, #66. Python 3, exact rationals. Coefficients start at degree zero.
"""
from fractions import Fraction as F
from itertools import product


def add(*polys):
    out = [F(0)] * max(map(len, polys))
    for poly in polys:
        for i, a in enumerate(poly):
            out[i] += a
    return out


def mul(*polys):
    out = [F(1)]
    for poly in polys:
        new = [F(0)] * (len(out) + len(poly) - 1)
        for i, a in enumerate(out):
            for j, b in enumerate(poly):
                new[i + j] += a * b
        out = new
    return out


def reflect(poly):
    return [(-1)**i * a for i, a in enumerate(poly)]


def probes():
    # Signed digit = factor and nonzero exponent. Split each fifth power
    # starting with c into its first half and the inverse of its second half.
    names = {()}
    for n in range(1, 6):
        for exps in product(range(1, 5), repeat=n):
            names.add(tuple((-1)**i * e for i, e in enumerate(exps)))
            names.add(tuple(-(-1)**i * e for i, e in enumerate(exps)))
    paired = set()
    for i, j in product(range(1, 5), repeat=2):
        u, v = (i, -j, i, -j, i), (j-5, 5-i, j-5, 5-i, j-5)
        assert u in names and v in names and u not in paired and v not in paired
        paired.update([u, v])
    assert len(names) == 2729 and len(paired) == 32
    assert len(names) - len(paired)//2 == 2713


def localize(shift, s, R):
    """Produce the symmetric local test for H(t²)(s-t²)R(t)²/9."""
    k = 35+shift
    g = [k, -22, 3]
    p = mul([5, 1], reflect(g))
    a = 1/(10*k)
    c = 21*a/(22*shift)
    d = 111*a/(4070+22*k)
    assert 4*a*c > (7*c/3)**2 and 4*a*d > (37*d/3)**2 and s >= 25
    z = add(mul([5, -1], [5, -1], [a, -7*c/3, c]), mul([s-25], [a, -37*d/3, d]))
    pz = mul(p, z)
    assert add(pz, reflect(pz)) == [s, 0, -1, 0, 0, 0, 0, 0]
    factor = mul([F(1, 3)], R, reflect(g))
    assert len(factor)-1 + 2 == 8
    block = mul([5, 1], g, z, factor, factor)
    result = add(block, reflect(block))
    assert not any(add(result, mul([-F(1, 9)], g, reflect(g), [s, 0, -1], R, R)))
    return result


def count_bound(shift, limit, poly, moments, offset):
    """Test H(X) P(X)^2 by local norms and the bound on forced 12-turn lists."""
    assert isinstance(shift, (int, F)) and isinstance(limit, int) and limit >= 0
    assert len(poly) == 3 and poly[2] and all(isinstance(a, (int, F)) for a in poly)
    P = [poly[0], 0, poly[1], 0, poly[2]]
    k = 35+F(shift)
    g = [k, -22, 3]
    a = 1/(10*k)
    d = 111*a/(4070+22*k)
    z = [a, -37*d/3, d]
    assert d > 0 and 4*a*d > z[1]**2
    pz = mul([5, 1], reflect(g), z)
    assert not any(add(pz, reflect(pz), [-1]))
    factor = mul(reflect(g), P)
    assert len(factor)-1 + 1 == 7
    block = mul([5, 1], g, z, factor, factor)
    test = mul(g, reflect(g), P, P)
    assert not any(add(block, reflect(block), mul([-1], test)))
    assert not any(test[1::2]) and len(test) == 13 and test[12] == 9*poly[2]**2

    # For each nonzero endpoint turn there are three ways to split it.
    splits = [sum((a+b) % 5 == j for a, b in product(range(1, 5), repeat=2))
              for j in range(1, 5)]
    assert splits == [3]*4
    tails = 5*4*sum(splits)
    assert tails == 240 and offset+tails == 929805
    constant = sum(a*m for a, m in zip(test, moments)) + test[12]*(offset+tails)
    slope = 5*test[12]
    upper = constant + slope*limit
    assert slope > 0 and upper < 0
    print("Shift", shift, "local J at most", limit, "gives upper value", upper)
    return upper


def lower_bound(column):
    assert all(x.denominator == 1 for x in column)
    return sum(a * 5**i for i, a in enumerate(column))


def check():
    probes()
    # p_j counts nonbacktracking paths.
    walks = [[1], [0, 1]]
    for j in range(2, 13):
        walks.append(add(mul([0, 1], walks[-1]), mul([-5 if j == 2 else -4], walks[-2])))
    moments = []
    for j, poly in enumerate(walks[:11]):
        diagonal = {0: 1, 10: 5*16}.get(j, 0)
        assert poly[-1] == 1
        moments.append(diagonal - sum(a*m for a, m in zip(poly[:-1], moments)))
    assert moments == [1, 0, 5, 0, 45, 0, 485, 0, 5725, 0, 71525]

    F7 = add(walks[7], mul([-5], walks[5]))
    shift = F(492473, 100000)
    R = mul([-F(369, 100), 0, 1], [-F(15, 100), 0, 1])
    block = localize(shift, F(11321419, 450000), R)
    total = add(mul(F7, F7), block)
    assert not any(total[11:])
    upper = sum(a*m for a, m in zip(total, moments))
    assert upper == F(2280492677877451939268748899, 162000000000000000000000)
    assert upper < 14078 < lower_bound(F7) == 14080
    print("Shift", shift, "local upper value", upper, "integer lower bound", lower_bound(F7))

    # A second column and one unknown moment.
    F8 = add(walks[8], mul([-2], walks[6]), mul([-21], walks[4]), mul([-4], walks[2]))
    shift = F(984989, 200000)
    block = localize(shift, 25, [F(11, 25), 0, -F(471, 125), 0, 1])

    def excess(column):
        return add(mul(column, column), [-lower_bound(column)])

    tests = [add(excess(F7), block),
             add(excess(F8), mul([0, 0, 1], block), mul([F(2072567, 900000)], excess(F7)))]
    assert tests[0][12] < 0 < tests[1][12]
    for test in tests:
        assert not any(test[13:]) and not any(test[1::2])
        boundary = -sum(a*m for a, m in zip(test, moments)) / test[12]
        assert 936395 < boundary < 936405
        print("12th moment", "<=" if test[12] < 0 else ">=", boundary)
    # The twelfth nonbacktracking diagonal counts walks in groups of ten.
    offset = -sum(a*m for a, m in zip(walks[12], moments))
    assert offset == 929565 and (936395 - offset) % 10 == 0
    print("Shift", shift, "requires a twelfth moment strictly between adjacent allowed residues.")

    # Only import rational parameters. The separate coset scans establish J_MAX.
    upper = count_bound(F(5001, 1000), 576, [11, -25, 5], moments, offset)
    assert upper == -F(2094037679, 10**6)
    from twelve import CUTOFF, J_MAX, POLY
    count_bound(CUTOFF, J_MAX, POLY, moments, offset)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so the checks are enabled.")
    check()
