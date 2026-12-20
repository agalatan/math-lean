"""codex-2f29. An explicit exponent-five proof for one 42-letter class.

The alternating generators x,y have exponents recorded modulo five.
A P(i,m,k) move rotates i syllables, then replaces an initial k-syllable
segment u of r^5=uv (r the first m syllables) by v^-1.
An S(f,b,c) move sends generator g of parity f to (g h^b)^c, fixing
the other generator h. This is invertible. The generator g maps back to g^(1/c) h^-b.
Every line normalizes by independent rescaling, cyclic rotation,
inversion and swapping generators. All moves preserve triviality
in B(2,5) in both directions. No quotient oracle is used.
"""

if not __debug__:
    raise RuntimeError("Assertions required")


def norm(s):
    v = [pow(int(c), -1, 5) for c in s[:2]]
    return "".join(str(int(c) * v[i % 2] % 5) for i, c in enumerate(s))


def canon(s):
    if not s:
        return ""
    return min(norm(v[i:] + v[:i]) for v in (s, s[::-1]) for i in range(len(s)))


def append(t, i, a):
    if t and t[-1][0] == i:
        a = (a + t.pop()[1]) % 5
    if a:
        t.append((i, a))


def cyclic(t):
    while len(t) > 1 and t[0][0] == t[-1][0]:
        append(t, *t.pop(0))
    assert len(t) % 2 == 0
    return "".join(str(x[1]) for x in t)


def shear(s, first, shift, power):
    assert first in (0, 1) and 1 <= power <= 4
    t = []
    for i, c in enumerate(s):
        if i % 2 != first:
            append(t, 1 - first, int(c))
            continue
        n = power * int(c) % 5
        pair = [(first, 1), (1 - first, shift)]
        if n > 2:
            pair = [(i, 5 - b) for i, b in pair[::-1]]
            n = 5 - n
        for g, b in pair * n:
            append(t, g, b)
    return cyclic(t)


def replace(s, i, m, k):
    a = s[i:] + s[:i]
    r = a[:m] * 5
    assert 0 < m <= len(a) and m % 2 == 0 and 1 <= k <= min(len(a), len(r))
    assert a[:k] == r[:k]
    t = []
    for j in range(len(r) - 1, k - 1, -1):
        append(t, j % 2, 5 - int(r[j]))
    for j in range(k, len(a)):
        append(t, j % 2, int(a[j]))
    return cyclic(t)


def signed(s):
    return "".join(
        ("xy"[i % 2] if c in "12" else "XY"[i % 2]) * min(int(c), 5 - int(c))
        for i, c in enumerate(s)
    )


def verify(s, moves):
    print(s, signed(s))
    for op, *args in moves:
        assert op in ("P", "S")
        s = canon((replace if op == "P" else shear)(s, *args))
        print(op, *args, "->", s or "1")
    assert not s


def signed_class(digits):
    """Least signed class. Rotation includes a swap, reversal allows inversion."""
    d = list(map(int, digits))
    assert len(d) == 36 and len(signed(digits)) == 42
    return min(
        "".join(str(v * (a if i % 2 else b) % 5) for i, v in enumerate(t[k:] + t[:k]))
        for t in (d, d[::-1])
        for a in [1, 4]
        for b in [1, 4]
        for k in range(len(d))
    )


def compress(word):
    t = []
    for c in word:
        append(t, int(c.lower() in "yb"), 1 if c.islower() else 4)
    return cyclic(t)


def mixed(m):
    t = []
    for k in (4, 2, 0, 3, 1):
        for i, e in enumerate([1, 1, 4, m - k, 4, 4, 1, k]):
            append(t, i % 2, e % 5)
    return cyclic(t)


if __name__ == "__main__":
    verify(
        "111141441411434412113421424413114444",
        [
            ("P", 7, 2, 4),
            ("P", 3, 2, 3),
            ("P", 9, 2, 3),
            ("P", 35, 4, 8),
            ("S", 0, 2, 4),
            ("P", 31, 4, 10),
            ("S", 1, 1, 1),
            ("P", 20, 6, 17),
            ("P", 0, 2, 5),
            ("P", 0, 2, 4),
            ("P", 0, 2, 5),
            ("P", 11, 4, 10),
            ("S", 0, 2, 1),
            ("P", 0, 2, 7),
            ("P", 0, 2, 7),
            ("P", 0, 2, 10),
        ],
    )

    classes = [
        "111141441411434412113421424413114444",
        "111142441411444412114144214344131134",
        "111431243114114441141134213411144144",
        "111441343134411411444114212421144144",
    ]
    words = [
        "aabAABaBBabAbbABababABABaBabAbABabbabABBAB",
        "aabABABaBBabAbABababABBABaBabAABabbabAbbAB",
        "YXyXYxxyXXYxxyXYXyxYxyXYXyxxYXXyxxYXyXYxyx",
        "xYxyXYXXyXXYXXyXYxyxYXyXYxyxxYxxyxxYxyXYXy",
    ]
    assert [signed_class(compress(w)) for w in words] == classes
    assert [signed_class(mixed(i)) for i in range(4)] == [
        classes[j] for j in (0, 1, 1, 0)
    ]
    moves = [("P", 0, 2, 1)] * 5 + [("P", 15, 4, 1)] + [("P", 0, 2, 1)] * 3
    verify(canon(mixed(4)), moves)
