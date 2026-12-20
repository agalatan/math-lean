"""codex-8e3d · #153. Generate the two change-of-row scans in QUARTER.md."""
from itertools import product


def inv(word):
    return word[::-1].swapcase()


def red(word):
    s = ""
    for x in word:
        if s and s[-1] == x.swapcase():
            s = s[:-1]
        elif s.endswith(x + x):
            s = s[:-2] + x.swapcase() * 2
        else:
            s += x
    return s


def power(word, k):
    return red((word if k >= 0 else inv(word)) * abs(k))


def shift(w, j):
    return "".join(chr((ord(c.lower()) - 97 + j) % 5 + (97 if c.islower() else 65)) for c in w)


def collect(word):
    # Before collection the shift is b. A positive b on the left of a
    # row letter subtracts one from its index. All inputs have shift zero.
    h, s = 0, ""
    for c in word:
        if c in "bB":
            h += -1 if c == "b" else 1
        else:
            assert c in "aA"
            s += shift(c, h)
    assert h % 5 == 0
    return red(s)


def cyclic(w):
    w = red(w)
    while w:
        if w[0] == w[-1].swapcase():
            w = w[1:-1]
        elif w[:2] == w[-1]*2:
            w = red(w[-1] + w[:-1])
        elif w[-2:] == w[0]*2:
            w = red(w[1:] + w[0])
        else:
            break
    return w


def canonical(w):
    return min(u[i:] + u[:i] for u in (w, inv(w)) for i in range(len(u)))


def comm(x, y):
    return red(inv(x) + inv(y) + x + y)


def conjugate(x, y):
    return red(inv(y) + x + y)


def forward(m, n):
    A = comm(m, conjugate(m, n)*2)
    g = red(inv(n)*2 + m)
    return comm(A, g)


def translates(words):
    return {canonical(shift(w, i)) for w in words for i in range(5)}


def norms():
    # Keep fifth powers of letters separately, since cyclic() erases them.
    words = set()
    for length in (1, 2, 3):
        for pieces in product("aA", *(["aAbBcCdDeE"] * (length-1))):
            w = "".join(pieces)
            if w != red(w):
                continue
            for d in range(5):
                v = cyclic("".join(shift(w, d*i) for i in range(5)))
                if v:
                    words.add(v)
    ans = {c*5 for c in "abcde"} | translates(words)
    assert len(ans) == 263
    return ans


def case(j, common):
    # Form the relators first on the original letters, then substitute
    # m = a, n = a^2 b. This fixes when cubes are reduced.
    def mark(w):
        return red("".join({"a": "a", "A": "A", "b": "aab", "B": "BAA"}[c] for c in w))

    m, n = "a", "b"
    t = red(power(m, j) + n)
    u = mark(t)
    v = red(inv(u) + mark(conjugate(t, m)))
    loops = [collect(conjugate(v, power(u, k))) for k in range(-2, 3)]
    relations = []
    for k in range(-2, 3):
        p = red(power(t, k) + m)
        v = red(power(p, -j) + t)
        relations.append(cyclic(collect(mark(forward(p, v)))))
    words = sorted(common | translates(relations), key=lambda x: (len(x), x))
    assert len(words) == 288
    print(len(loops), *loops, len(words), *words)


if __name__ == "__main__":
    shared = norms()
    for j in (2, -2):
        case(j, shared)
