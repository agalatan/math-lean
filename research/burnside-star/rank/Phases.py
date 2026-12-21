"""codex-8e3d · #201. Exact small calculations in Phases.md, no ordinary descent assumed."""
from itertools import product
from math import comb

if not __debug__:
    raise RuntimeError("Enable assertions")

# Degree order 1, s, t, s², st, s²t. Relations s³ = 0 and t² = -s².
zero = (0,) * 6
one = (1,) + zero[1:]


def add(*xs):
    return tuple(sum(col) % 5 for col in zip(*xs))


def s(x):
    a, b, c, _, e, _ = x
    return (0, a, 0, b, c, e)


def t(x):
    a, b, c, d, _, _ = x
    return (0, 0, a, -c % 5, b, d)


def shift(x, diff, k):
    for _ in range(k % 5):
        x = add(x, diff(x))
    return x


def rank_checks():
    socle = []
    for x in product(range(5), repeat=6):
        assert s(t(x)) == t(s(x))
        assert s(s(s(x))) == add(t(t(x)), s(s(x))) == zero
        if s(x) == t(x) == zero:
            socle.append(x)
    assert socle == [zero[:-1] + (i,) for i in range(5)]
    # In the quotient by the difference relations the top coefficient
    # after translating r is the proposed character's table.
    for j, k in product(range(5), repeat=2):
        def f(y, z):
            return ((z % 5) * comb(y % 5, 2) - comb(z % 5, 3)) % 5

        w = shift(shift(one, t, k), s, j)
        assert w[-1] == f(j, k)
        assert (f(j+3,k)-3*f(j+2,k)+3*f(j+1,k)-f(j,k)) % 5 == 0
        assert (f(j+2,k)-2*f(j+1,k)+2*f(j,k)-2*f(j,k+1)+f(j,k+2)) % 5 == 0
        if k == 4:
            assert (-comb((j-2)%5,2)-3*comb((j-1)%5,2)-comb(j,2)+1) % 5 == 0
    rows = [zero]
    for k in range(5):
        rows.append(add(rows[-1], shift(one, t, k)))
    assert rows[-1] == zero
    for i, j in product(range(1,4), range(5)):
        assert shift(rows[i], s, j)[-1] == comb(i,2)*comb(j,2) % 5
    for step in (1, 2, 3, 4):
        value = add(*(shift(rows[(step*j)%5], s, j) for j in range(5)))
        assert value == zero[:-1] + (3 if step in (2,3) else 0,)
    print("Both pentagons zero, both stars 3 s²t, socle order", len(socle))


def marked_checks():
    # Keep integer powers of the first generator between the other letters.
    # An element is (current height, list of Schreier letters with signs).
    terms = []
    height = 0
    # v0 v2 v4 v1 v3 with v4 eliminated using the forward pentagon.
    for letter in "acDCBAbd":
        i = "abcd".index(letter.lower())
        sign = 1 if letter.islower() else -1
        if i:
            terms.append((i, (height - (sign < 0)) % 5, sign))
        height += sign
    assert height == 0
    assert terms == [(2,1,1),(3,1,-1),(2,0,-1),(1,4,-1),(1,3,1),(3,4,1)]
    assert sum(comb(i,2)*comb(j,2)*sign for i,j,sign in terms) % 5 == 3
    print("Star rewriting and phase sum verified")


if __name__ == "__main__":
    rank_checks()
    marked_checks()
