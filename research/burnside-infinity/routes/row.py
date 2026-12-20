"""codex-2f29. Restricted row laws and a mixed obstruction. See towers.md."""

from itertools import product, permutations, combinations_with_replacement

if not __debug__:
    raise RuntimeError("Enable assertions")

N = 12
S = [
    {
        (2, 0): 1,
        (3, 1): 1,
        (4, 0): 3,
        (5, 1): 3,
        (7, 1): 1,
        (7, 2): 1,
        (7, 3): 1,
        (7, 4): 3,
        (9, 0): 1,
        (9, 1): 3,
        (9, 2): 3,
        (9, 3): 4,
        (9, 4): 4,
        (9, 5): 3,
        (9, 6): 2,
        (10, 8): 1,
        (11, 10): 1,
    },
    {(4, 2): 1, (5, 3): 1, (6, 4): 1, (8, 5): 1, (9, 7): 1, (10, 9): 1},
    {
        (4, 2): 1,
        (5, 3): 1,
        (6, 4): 1,
        (7, 4): 4,
        (8, 5): 1,
        (9, 0): 4,
        (9, 2): 1,
        (9, 4): 2,
        (9, 6): 1,
        (9, 7): 1,
        (10, 0): 2,
        (10, 2): 2,
        (10, 4): 4,
        (10, 6): 3,
        (10, 9): 1,
    },
    {(7, 2): 3, (7, 4): 4, (9, 0): 4, (9, 4): 2, (9, 6): 1},
    {
        (1, 0): 1,
        (3, 2): 1,
        (5, 4): 1,
        (6, 0): 1,
        (7, 0): 4,
        (7, 2): 4,
        (7, 4): 4,
        (8, 6): 1,
        (9, 0): 1,
        (9, 2): 4,
        (9, 4): 4,
        (9, 6): 1,
        (10, 6): 1,
    },
]
X = list(range(5))
I = {(i, i): 1 for i in range(N)}


def add(a, b):
    v = a.copy()
    for i, c in b.items():
        v[i] = (v.get(i, 0) + c) % 5
    return {i: c for i, c in v.items() if c}


def mul(a, b):
    p = {}
    for (i, j), v in a.items():
        for (k, l), w in b.items():
            if j == k:
                p[i, l] = (p.get((i, l), 0) + v * w) % 5
    return {i: c for i, c in p.items() if c}


def power(a, k):
    b = I
    for _ in range(k):
        b = mul(b, a)
    return b


def evalword(w, t):
    a = I
    for c in w:
        if c == "X":
            t = (t + 1) % 5
        elif c == "x":
            t = (t - 1) % 5
        elif c == "y":
            a = mul(a, Y[t])
        elif c == "Y":
            a = mul(a, power(Y[t], 4))
        else:
            raise ValueError(c)
    return a


Y = [add(I, a) for a in S]


def polar(T):
    v = {}
    for o in set(permutations(T)):
        w = sum(o, ())
        if w in M:
            v = add(v, M[w])
    assert not v


if __name__ == "__main__":
    M = {(): I}
    for d in range(1, 8):
        for t, v in list(M.items()):
            if len(t) == d - 1:
                for i, a in enumerate(S):
                    r = mul(v, a)
                    if r:
                        M[t + (i,)] = r
    assert max(map(len, M)) == 6
    print("nonzero words", len(M))
    for s in combinations_with_replacement(X, 5):
        polar(tuple((i,) for i in s))
    for s in combinations_with_replacement(X, 4):
        for t in product(X, repeat=2):
            polar(tuple((i,) for i in s) + (t,))
    print("all row fifth powers verified by polarization")
    for i in X:
        assert power(Y[i], 5) == I
        z = mul(mul(Y[(i + 1) % 5], power(Y[i], 2)), power(Y[(i + 2) % 5], 4))
        assert mul(Y[i], z) == mul(z, Y[i])
    W = "YXyXYxxyXXYxxyXYXyxYxyXYXyxxYXXyxxYXyXYxyx"
    E = "YXYxyXyx"
    for i, j in product(X, repeat=2):
        a, b = evalword(W, i), evalword(E, j)
        if mul(a, b) != mul(b, a):
            print("failure", i, j)
        assert (mul(a, b) != mul(b, a)) == (i == j == 0)
    # A missing mixed norm prevents the permutation pair from factoring through B.
    assert evalword("yx" * 5, 0) != I
    print("twists and (W,E) failure checked. The mixed law (yx)^5 fails.")
