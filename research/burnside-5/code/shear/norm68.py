"""codex-8e3d, #803. Exact free word operations. Uppercase denotes inverse."""

import json
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Replay requires Python assertions")

TARGET = "AbabAbaBABBabbAbaBBABBaBAbaBBAbbaBBAbbaBABaBBAbbaBBAbbabbAbabABBaBBAbbaBBAbaBABBaBBABBaB"


def inv(s):
    return s[::-1].swapcase()


def prod(*words):
    out = []
    for w in words:
        for x in w:
            if out and out[-1] == x.swapcase():
                out.pop()
            else:
                out.append(x)
    return "".join(out)


def power(s, i):
    return prod((s if i > 0 else inv(s)) * abs(i))


def comm(x, y):
    return prod(inv(x), inv(y), x, y)


def marked(x, y):
    def M(r, s):
        return prod((r + s + s + r) * 2, r, s)

    A, C = M(x, inv(y)), M(inv(y), inv(x))
    P = prod(inv(x) * 2, y, x, y, x, inv(y) * 2)
    return prod(A, inv(C)), prod(inv(y) * 2, inv(P), A, y * 2)


# Coefficients of the integral Magnus expansion through degree 7.
# Binary tree indexing by words, sentinel 1.
DEG = 7
N = 2 ** (DEG + 1)
ID = [0, 1] + [0] * (N - 2)


def magnus(w):
    v = ID[:]
    for c in w:
        b = int(c.lower() == "b")
        if c.islower():
            for i in range(N // 2 - 1, 0, -1):
                v[2 * i + b] += v[i]
        else:
            for i in range(1, N // 2):
                v[2 * i + b] -= v[i]
    return v


def lyndon(s):
    return all(s < s[j:] for j in range(1, len(s)))


def join_reduced(*words):
    # All arguments must already be freely reduced.
    w = ""
    for r in words:
        limit = min(len(r), len(w))
        if not limit:
            w += r
            continue
        opposite = inv(w[-limit:])
        l = 0
        if opposite == r[:limit]:
            l = limit
        elif opposite[0] == r[0]:
            h = limit
            while l + 1 < h:
                m = (l + h) // 2
                if opposite[:m] == r[:m]:
                    l = m
                else:
                    h = m
        w = w[: len(w) - l] + r[l:]
    return w


def roots_product(roots):
    return join_reduced(*(join_reduced(*([r] * 5)) for r in roots))


def invert_roots(roots):
    return [inv(r) for r in reversed(roots)]


def mul(v, w):
    a = [0] * N
    for i, x in enumerate(v):
        if not x:
            continue
        for j in range(1, 1 << (DEG + 2 - i.bit_length())):
            if w[j]:
                k = j.bit_length() - 1
                a[((i - 1) << k) + j] += x * w[j]
    return a


def scaled(s, n):
    if len(s) == 1:
        return s * n
    l = next(j for j in range(1, len(s)) if lyndon(s[j:]))
    u = 1
    while (u + 1) ** len(s) <= n**l:
        u += 1
    return comm(scaled(s[:l], u), scaled(s[l:], n // u))


def solve(word, degree=6):
    limit = 1 << (degree + 1)
    v = magnus(word)[:limit] + [0] * (N - limit)
    assert not any(v[2:4]) and not any(i % 5 for i in v[2:])
    # (1+D)^(1/5), exact through degree 7 since D has degree >=2.
    v[1] = 0
    p = mul(v, v)
    q = mul(v, p)
    z = [x // 5 - 2 * (y // 25) + 6 * (k // 125) for x, y, k in zip(v, p, q)]
    z[1] = 1
    out = []
    for i in range(4, limit):
        s = bin(i)[3:].replace("0", "a").replace("1", "b")
        if not lyndon(s):
            continue
        while z[i]:
            r = scaled(s, abs(z[i]))
            if z[i] < 0:
                r = inv(r)
            out.append(r)
            z = mul(z, magnus(inv(r)))
    assert z[:limit] == ID[:limit]
    return prod(*reversed(out))


def runs(w):
    from itertools import groupby

    return ["".join(r) for _, r in groupby(w)]


def bridge():
    """Track w = (product of fifths) g [h,t] g^-1 in the free group."""
    h, t = marked("b", "Aba")
    w, g, roots = comm(h, t), "", []

    def rotate(p):
        nonlocal w, g, roots
        assert w.startswith(p)
        w = prod(inv(p), w, p)
        g = prod(inv(p), g)
        roots = [prod(inv(p), r, p) for r in roots]

    def reduce():
        nonlocal w
        while True:
            p = ""
            for u in runs(w):
                if len(u) > 2:
                    roots.insert(0, prod(p, inv(u[0]), inv(p)))
                    w = prod(roots[0] * 5, w)
                    break
                p += u
            else:
                if len(runs(w)) == 1 or w[0].lower() != w[-1].lower():
                    return
                rotate(runs(w)[0])

    reduce()
    for n, i, r in [(76, 36, "abbABB"), (72, 10, "Abbabb"), (72, 8, "ABaB")]:
        assert len(runs(w)) == n
        rotate("".join(runs(w)[:i]))
        assert w.startswith(r)
        roots.insert(0, inv(r))
        w = prod(inv(r) * 5, w)
        reduce()
    assert len(roots) == 7 and len(runs(w)) == 68
    assert all(r.count("a") == r.count("A") for r in roots)
    assert sum(r.count("b") - r.count("B") for r in roots) == -2
    for row in marked("a", "b"):
        assert all(x % 5 == 0 for x in magnus(row)[2:16])
    assert w == TARGET == prod(roots_product(roots), g, comm(h, t), inv(g))
    return roots, g


def correct(w, rs):
    residue = prod(inv(roots_product(rs)), w)
    u = solve(residue)
    residual = prod(inv(u) * 5, residue)
    v = magnus(residual)
    assert v[:128] == ID[:128]
    return (rs + [u], residual, v[128:])


def table():
    h, t = marked("b", "Aba")
    q = prod(inv(t), h)
    assert comm(q, t) == comm(h, t)
    rs = [prod("BB", r, "bb") for r in ["Ab", "ABB", "aaaa", "Abb", "AB"]]
    D, Q, x = correct(q, ["abbA"])
    E, T, y = correct(t, rs)
    print(
        "adjuster lengths", len(D[-1]), len(E[-1]), "remaining lengths", len(Q), len(T)
    )
    witness = next(
        (i, j, x[i] * y[j] - y[i] * x[j])
        for i in range(128)
        for j in range(128)
        if (x[i] * y[j] - y[i] * x[j]) % 5
    )
    print("degree 14", witness)
    start, g = bridge()
    out = start[:]
    # Remove powers from the right, keeping the original prefix.
    for p, rs in [
        (prod(g, inv(q), inv(t), q), E),
        (prod(g, inv(q), inv(t)), D),
        (prod(g, inv(q), inv(t), roots_product(E)), invert_roots(E)),
        (prod(g, inv(q), roots_product(D)), invert_roots(D)),
    ]:
        for r in rs:
            p = prod(p, r * 5)
        for r in reversed(rs):
            p = prod(p, inv(r) * 5)
            out.append(prod(p, r, inv(p)))
    assert prod(roots_product(out), g, comm(Q, T), inv(g)) == TARGET
    print("roots", len(out), sum(map(len, out)))
    return out, g, Q, T


def horizontal(w):
    return all((w.count(x) - w.count(x.upper())) % 5 == 0 for x in "ab")


def invisible(w):
    # Sufficient test. The cyclic reversal condition can be checked in F.
    if horizontal(w):
        return True
    i = 0
    while w[i] == inv(w[-i - 1]):
        i += 1
    s = w[i : len(w) - i]
    return s[::-1] in s + s


def coefficient(w, pattern):
    # Integral coefficient of one monomial, using only its prefixes.
    c = [1] + [0] * len(pattern)
    updates = {
        x: [
            (j, 1 if x.islower() else -1)
            for j in (
                range(len(pattern)) if x.isupper() else reversed(range(len(pattern)))
            )
            if pattern[j] == x.lower()
        ]
        for x in "abAB"
    }
    for x in w:
        for i, k in updates[x]:
            c[i + 1] += k * c[i]
    return c[-1]


def right_words():
    data = json.loads(Path(__file__).with_suffix(".json").read_text())
    c = comm(comm(comm("b", "a"), "b"), comm(comm("b", "a"), "a"))
    assert not any(magnus(c)[2:64])

    def conj(g):
        return prod(g, c, inv(g))

    low = [conj(g) for g in data["low"]]
    blocks = low[:]
    for g, digits in data["high"]:
        assert len(digits) <= len(low)
        blocks.append(
            prod(
                conj(g),
                *(power(w, [0, 1, 2, -2, -1][int(d)]) for w, d in zip(low, digits))
            )
        )
    for row in data["right"]:
        yield prod(*(power(blocks[i], j) for i, j in row))


def lift():
    left = []
    for r, s in [
        ("babbA", "bABAbbaab"),
        ("abaaB", "aBABaabba"),
        ("abAAbb", "bABABAbbabab"),
    ]:
        assert invisible(s)
        assert magnus(r)[:4] == magnus(s)[:4]
        assert all((a - b) % 5 == 0 for a, b in zip(magnus(r)[:16], magnus(s)[:16]))
        u = solve(prod(r * 5, inv(s) * 5), 7)
        assert horizontal(u)
        line = [r, inv(s), inv(u)]
        assert magnus(roots_product(line)) == ID
        left.append(line)
    left.append([prod("a", w, "A") for w in left[2]])
    return left


def simultaneous():
    out, g, Q, T = table()
    assert all(invisible(r) for r in out)
    right = list(right_words())
    left = lift()
    assert len(right) == len(left) == 4
    pattern = "aababbb" + "aabbbbb"
    value = coefficient(Q, pattern[:7]) * coefficient(T, pattern[7:]) - coefficient(
        T, pattern[:7]
    ) * coefficient(Q, pattern[7:])
    assert len(out) == 23 and value == -2022438
    delta = []
    for rs, k in zip(left, right):
        # [L,K] = L^-1 K^-1 L K with L a product of three fifth powers.
        l = roots_product(rs)
        part = invert_roots(rs) + [join_reduced(inv(k), r, k) for r in rs]
        delta.extend(part)
        assert roots_product(part) == join_reduced(inv(l), inv(k), l, k)
        value -= coefficient(l, pattern[:8]) * coefficient(
            k, pattern[8:]
        ) - coefficient(k, pattern[:6]) * coefficient(l, pattern[6:])
    error = join_reduced(inv(roots_product(delta)), g, comm(Q, T), inv(g))
    roots = out + delta
    assert join_reduced(roots_product(roots), error) == TARGET
    print("combined", len(roots), "roots, total length", sum(map(len, roots)))
    print("residual length", len(error), pattern, value)
    assert (len(roots), value) == (47, -220535439)
    if sys.argv[1:] == ["--inputs"]:
        print(
            json.dumps(
                {
                    "pre": [r for r in out if not horizontal(r)],
                    "left": [[r for r in rs if not horizontal(r)] for rs in left],
                }
            )
        )
    return roots, error


if __name__ == "__main__":
    roots, error = simultaneous()
    if sys.argv[1:] == ["--emit"]:
        print(json.dumps({"roots": roots, "error": error}))
