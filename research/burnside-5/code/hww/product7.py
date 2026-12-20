# codex-8e3d, #175. Construct and replay nine fifths modulo gamma_8.
from example import C, inverse, label, lyndon, magnus, word


def mul(x, y):
    z = [0] * len(x)
    for i, c in enumerate(x):
        if not c:
            continue
        L = 1
        while i * L < len(x):
            b = (i - 1) * L
            for j in range(L, 2 * L):
                z[b + j] += c * y[j]
            L *= 2
    return z


def power(x, n):
    if n == 0:
        return [0, 1] + [0] * (len(x) - 2)
    if n == 1:
        return x
    y = power(mul(x, x), n // 2)
    return mul(y, x) if n % 2 else y


seeds = [
    "aBAbABabaBAbABabaBBAbabABab",
    "ABAba",
    "BAABabABabABAbaBabABAbaaBABabAbaBABabb",
    "BBABAbaBAAbaBaBAbabABab",
    "bAbABAbABabaBAbaBABabaaaabaBABabb",
    "bAABab",
    "AbaBAbABabaBAbaBABabAbaBABabb",
    "B",
    "ABabABAbaaBABabb",
]


def lift7():
    rhs = inverse("".join(w * 5 for w in seeds[:-1])) + word
    f = magnus(rhs, 7)
    v = magnus(seeds[-1], 7)
    adj = []
    for i in range(2, 256):
        w = label(i)
        if not lyndon(w):
            continue
        n, r = divmod(f[i] - power(v, 5)[i], 5)
        assert not r, (w, n, r)
        if not n:
            continue
        adj.append((w, n))
        v = mul(v, power(magnus(C(w) if n > 0 else inverse(C(w)), 7), abs(n)))
    assert f == power(v, 5)
    return adj


def replay(adj):
    # Evaluate all nine fifths forward and check the first failure.
    val = magnus("".join(w * 5 for w in seeds[:-1]), 8)
    last = magnus(seeds[-1], 8)
    for w, n in adj:
        last = mul(last, power(magnus(C(w) if n > 0 else inverse(C(w)), 8), abs(n)))
    value = mul(val, power(last, 5))
    goal = magnus(word, 8)
    assert value[:256] == goal[:256]
    i = next(i for i in range(256, 512) if goal[i] != value[i])
    print("first difference", label(i), goal[i], value[i])


if __name__ == "__main__":
    a = lift7()
    replay(a)
    for root in seeds[:-1]:
        print(root)
    print(seeds[-1], *(w + ":" + str(n) for w, n in a))
