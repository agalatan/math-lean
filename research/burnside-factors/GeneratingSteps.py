"""codex-8e3d, #502. Finite checks for GeneratingSteps.md, outside Lean."""

from collections import Counter
from itertools import product
from FourRuns import inv, power, red, sub


def rows():
    for i in range(1, 5):
        assert len({k % 5 for k in (i, -2*i, -i)}) == 3
        assert {k % 5 for k in (0, i, -i, 2*i, -2*i)} == set(range(5))
        assert -2*(2*i) % 5 == i
        for k in range(1, 5):
            assert (len({0, k, -i % 5}) == 3) == ((k+i) % 5 != 0)
    # C4 = (1+X^-2)(1+X^-1) C1 = -X C1 modulo the norm.
    assert sorted([(u+v) % 5 for u in (0, -2) for v in (0, -1)] + [1]) == list(range(5))
    print("Row indices and cyclic recurrence verified.")


def norm():
    # N is X - 1 and P denotes Phi. Products act on a in H from
    # the left, so a word ending in P vanishes. Expand X = 1 + N.
    def terms(*parts):
        words = [""]
        for part in parts:
            words = [w+r for w in words for r in (["", "N"] if part == "X" else [part])]
        return Counter(w for w in words if not w.endswith("P") and "PP" not in w)

    def coeff(degree):
        result = Counter()
        for word in product(["N", "XP"], repeat=4):
            if word.count("XP") != degree:
                continue
            # Strip the first X using commutation with N.
            result += terms(*"".join(word).replace("XP", "P", 1))
        return result

    linear = coeff(1)
    assert linear == Counter(["PNNN", "NPNN", "NNPN"])
    quadratic = coeff(2)
    assert quadratic == terms(*"NPXPN") + terms(*"PNXPN") + terms(*"PXPNN")
    # quadratic - Phi linear = X Phi N Phi N
    correction = sum((terms("P", *w) for w in linear.elements()), Counter())
    assert quadratic == correction + terms(*"XPNPN")
    print("Both noncommutative coefficients verified.")


def words():
    a, b = "a", "b"
    def conj(w, g):
        return red(inv(g)+w+g)

    J = "aabABABaBBabAbABababABBABaBabAABabbabAbbAB"
    v = conj(b, a)
    shift = red(b+a+a+power(v, -2))
    assert conj(v, inv(shift)) == "babAB"
    d = conj(J, shift+b+b)
    assert d.translate(str.maketrans("bB", "Bb")) == inv(d)
    for i, j in product(range(1, 5), repeat=2):
        s, t = power(b, i), power(a, j)
        reflect = str.maketrans("bB", "Bb")
        assert red(s+t+inv((s+t).translate(reflect))) == power(b, 2*i)
        p = red(s+t+inv(s))
        assert conj(p, power(b, 2*i)) == p.translate(reflect)
    # SecondFortyTwo, as in Burnside5/Core/SecondFortyTwo.lean
    h = "xYxyXYXXyXXYXXyXYxyxYXyXYxyxxYxxyxxYxyXYXy"
    assert len(h) == 42 and sub(h, "Yxy", "Y") == inv(h)
    print("Literal and SecondFortyTwo placements verified.")


if __name__ == "__main__":
    rows()
    norm()
    words()
