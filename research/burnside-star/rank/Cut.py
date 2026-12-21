"""codex-8e3d · #242. Five affine coordinates in two orientations, Python 3.10+."""
from itertools import product

J1 = "aabAABaBBabAbbABababABABaBabAbABabbabABBAB"
J2 = "aabABABaBBabAbABababABBABaBabAABabbabAbbAB"
Y1 = "AABAAbaaBaabb"
Y2 = "AABAAbbaaBaab"
K = range(5)
ZERO = (0, 0, 0, 0, 0)


def rotate(v, i):
    return tuple(v[(j-i) % 5] for j in K)


def compose(g, h):
    # (k,v) acts by t -> zeta^k t + v. Reduce mod Phi_5 at the end.
    k, v = g
    l, w = h
    return (k+l) % 5, tuple(x+y for x, y in zip(v, rotate(w, k)))


def inverse(g):
    k, v = g
    return -k % 5, tuple(-x for x in rotate(v, -k))


def image(w, swapped=False):
    if swapped:
        w = w.translate(str.maketrans("aAbB", "bBaA"))
    x, y, one = (1, ZERO), (3, (1, 0, 0, 0, 0)), (0, ZERO)
    row = x, y, inverse(y), inverse(x), one
    ans = []
    for start in K:
        i, g = start, one
        for c in w:
            if c in "aA":
                i = (i + (1 if c == "A" else -1)) % 5
            else:
                assert c in "bB"
                g = compose(g, row[i] if c == "b" else inverse(row[i]))
        k, v = g
        ans.append(((i-start) % 5, k, tuple(x-v[4] for x in v[:4])))
    return ans


def translations(w, swapped=False):
    a = image(w, swapped)
    assert all(i == k == 0 for i, k, v in a)
    return [v for i, k, v in a]


def mod11(v):
    return sum(x*3**i for i, x in enumerate(v)) % 11


def moments(word):
    h = 0
    steps = []
    for c in word:
        if c in "aA":
            h += 1 if c == "A" else -1
        else:
            steps.append((h, 1 if c == "b" else -1))
    assert h % 5 == 0
    s = sum(e for u, e in steps) % 5

    def moment(n, base):
        return sum(e*(u-base)**n for u, e in steps)*pow(s, -1, 5) % 5

    mean = moment(1, 0)
    return s, mean, moment(2, mean), moment(3, mean)


def check():
    assert moments(Y1) == (1, 0, 3, 3)
    assert moments(Y2) == (1, 4, 3, 2)
    zero = [(0, 0, 0, 0)]*5
    for n in range(1, 5):
        for letters in product("aAbB", repeat=n):
            assert translations("".join(letters)*5) == zero
    for w in (J1, Y1*5, Y2*5):
        assert translations(w) == zero
    assert translations(J1, True) == zero
    assert translations(J2) == [zero[0], zero[0], (-5, 0, 0, -5),
                                zero[0], (0, 0, -5, 0)]
    t = translations(J2, True)
    assert t[:2] == [(-1, 1, 1, -1), (4, 1, 1, 4)]
    assert list(map(mod11, t)) == [6, 3, 10, 7, 5]
    assert 3 not in {6*3**j % 11 for j in K}
    assert translations("bAABA"*5) != zero
    assert translations("bAABA"*5, True) != zero
    print("All 340 root words checked at all five indices.")
    print("J2 in the first action modulo 11:", list(map(mod11, translations(J2))))
    print("J2 in the second action modulo 11:", list(map(mod11, t)))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check()
