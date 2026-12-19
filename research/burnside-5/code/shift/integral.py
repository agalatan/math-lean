"""Exact integral walk bounds, codex-8e3d, #66. See notes/INTEGRAL.md.

The only graph inputs are the degree, the short relation counts and the
divisibility of the number of twelve-step returns proved in the note.
All coefficient lists are in ascending order, with no trailing zeros.
"""
from fractions import Fraction as Q


SOURCE = Q(492473, 100000)
CUTOFF = Q(984989, 200000)


def add(a, b, weight=1):
    c = list(a) + [0] * max(0, len(b) - len(a))
    for i, x in enumerate(b):
        c[i] += x * weight
    while c and not c[-1]:
        c.pop()
    return c


def product(*polys):
    result = [1]
    for p in polys:
        c = [0] * (len(result) + len(p) - 1)
        for i, x in enumerate(result):
            for j, y in enumerate(p):
                c[i+j] += x*y
        result = c
    return result


def even(p):
    """Write the given even polynomial in A as a polynomial in X=A^2."""
    assert not any(p[1::2])
    return p[::2]


def expect(p, moments):
    assert len(p) <= len(moments)
    return sum(x*m for x, m in zip(p, moments))


def integral_bound(f):
    """The sum of a column of f(A) is f(5). Its squared norm is at least this."""
    total = sum(x*5**i for i, x in enumerate(f))
    return add(even(product(f, f)), [-total])


def h(shift):
    k = 35 + shift
    return even(product([k, -22, 3], [k, 22, 3]))


def replay():
    p = [[1], [0, 1]]
    for j in range(2, 13):
        p.append(add([0] + p[-1], p[-2], -5 if j == 2 else -4))
    moments = [1]
    for i, count in enumerate([0, 0, 0, 0, 5*16], 1):
        coeff = even(p[2*i])
        assert coeff[-1] == 1
        moments.append(count - expect(coeff[:-1], moments))
    assert moments == [1, 5, 45, 485, 5725, 71525]
    assert even(p[12])[-1] == 1
    offset = -expect(even(p[12])[:-1], moments)
    assert offset == 929565
    print("Even moments", moments, "next is", offset, "mod 10")

    f7 = add(p[7], p[5], -5)
    assert f7[1::2] == [-584, 261, -30, 1]
    i7 = integral_bound(f7)
    assert i7[0] == -14080

    # Supplied Burnside-Shift, pp. 2–3. Subtract the column sum in advance.
    h0 = h(SOURCE)
    r, u = Q(369, 100), Q(15, 100)
    s = 60 + h0[1]/9 - 2*(r+u)
    assert s == Q(11321419, 450000) and s > 25
    z = product([-r, 1], [-u, 1])
    d = add(i7, product(h0, [s, -1], z, z), Q(1, 9))
    upper = expect(d, moments) + 14080
    assert upper == Q(2280492677877451939268748899, 162000000000000000000000)
    assert upper < 14078
    print("At", SOURCE, "the seventh column has upper bound", upper)

    # Two-column test. All moments above X^6 drop out before evaluation.
    f8 = add(add(add(p[8], p[6], -2), p[4], -21), p[2], -4)
    assert f8 == [80, 0, -683, 0, 281, 0, -31, 0, 1]
    i8 = integral_bound(f8)
    assert 80**2 - i8[0] == 64880
    q = [Q(11, 25), -Q(471, 125), 1]
    t = product([Q(1, 9)], h(CUTOFF), [25, -1], q, q)
    y = add(i7, t)
    z = add(i8, [0] + t)
    k = -z[7]
    assert k == Q(2072567, 900000) and k > 0
    z = add(z, i7, k)
    assert len(y) == len(z) == 7
    assert y[6] == -Q(272567, 900000) < 0
    assert z[6] == Q(43388888554679, 360000000000) > 0
    low, high = 936395, 936405
    assert low % 10 == offset % 10 and high == low + 10
    left = expect(z, moments + [low])
    right = expect(y, moments + [high])
    assert left == -Q(6493973141422331, 22500000000000) < 0
    assert right == -Q(12293885334163, 281250000000000) < 0
    assert SOURCE < CUTOFF < 5
    print("At", CUTOFF, "Z at", low, "is", left, "and Y at", high, "is", right)


if __name__ == "__main__":
    replay()
