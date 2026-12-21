"""codex-8e3d · #248. Three consecutive conjugates, 31 projective tests."""
from itertools import product

from StarReflect import J2, conj, inv, red, rewrite

L = "abAABBaBabABBABBababAbABBaBBabABABBaabAbbABBabb"
WEIGHTS = {35: 1, 39: 2, 47: 1, 71: 4, 79: 4, 143: 3, 151: 1, 157: 1, 429: 1}


def value(s):
    # Index 1 is the empty monomial. Bits after the leading one encode X,Y.
    v = [0]*512
    v[1] = 1
    for c in s:
        if c in "ab":
            for j in range(255, 0, -1):
                i = 2*j+(c == "b")
                v[i] = (v[i]+v[j]) % 5
        else:
            assert c in "AB"
            for j in range(1, 256):
                i = 2*j+(c == "B")
                v[i] = (v[i]-v[j]) % 5
    return sum(v[i]*t for i, t in WEIGHTS.items()) % 5


def row(c, d, e):
    return ["b"*(c*i % 5)+"A"+"b"*(d*i % 5)+"A"+"b"*(e*i % 5)+"aa"
            for i in range(5)]


def pentagon(v):
    return red("".join(v[(i+1) % 5]+inv(v[i]) for i in range(5)))


def cycle(s):
    # Each step preserves conjugacy in D. Stop at a minimum over rotations.
    s = red(s)
    while s:
        t = min((red(s[i:]+s[:i]) for i in range(len(s))), key=lambda u: (len(u), u))
        if len(t) == len(s):
            return t
        s = t
    return s


def check():
    for n in range(9):
        for s in product("ab", repeat=n):
            assert value(s*5) == 0
    table = [[value(pentagon(row(i, j, -1))) for j in range(1, 5)] for i in range(1, 5)]
    assert table == [[3, 1, 0, 1], [2, 1, 4, 3], [2, 0, 2, 1], [3, 3, 4, 0]]
    for c, d, e in product(range(5), repeat=3):
        assert value(pentagon(row(c, d, e))) == c*d*d*e*(2*c-d-e) % 5
    print("All 125 triples satisfy the formula.")
    print("511 tests on fifth powers. Values on the sixteen triples:", table)
    v = row(3, 2, -1)
    assert pentagon(v) == conj(J2, "baBBabb")
    assert rewrite(v[1]+v[2]+inv(v[1])+v[3]) == "TTxxWtXWXXtxww"
    assert cycle(pentagon(row(1, 3, -1))) == cycle(L.swapcase())
    print("42- and 47-letter comparisons verified in the free product.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check()
