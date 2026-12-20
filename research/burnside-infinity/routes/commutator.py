"""codex-2f29. Rebuild the free reduction and the class-21 approximation."""

from math import comb
from hashlib import sha256

if not __debug__:
    raise RuntimeError("Enable assertions")


def inv(s):
    return s[::-1].swapcase()


def red(s):
    t = []
    for c in s:
        if t and c == t[-1].swapcase():
            t.pop()
        else:
            t.append(c)
    return "".join(t)


def cm(x, y):
    return red(inv(x) + inv(y) + x + y)


def cyc(s):
    s = red(s)
    i = 0
    while i * 2 < len(s) and s[i] == s[~i].swapcase():
        i += 1
    return s[i : len(s) - i], i


def chain(s):
    w = s[0]
    for v in s[1:]:
        w = cm(w, v)
    return w


s = "babbababb" + "aaa"
u = chain(s[:-3])
z = chain(s)
w = cm("a", z)
assert w == inv(chain("babbababbaaaa"))
assert (
    sha256(w.encode()).hexdigest()
    == "56b60c1601818ee5e4f751425aac8f7d83187bc22691de0757ed6dcbd4224057"
)
assert (len(u), len(z), len(w)) == (594, 4764, 9526)
q = u[5:]
assert u == "BABAB" + q
r = inv(u) + "baba" + q
s = inv(r) + "A" + r
t = inv(s) + "A" + s
core = cm("a", t)
assert (len(r), len(s), len(t), len(core)) == (1187, 2375, 4751, 9504)


def direct():
    v = w
    roots = []
    while True:
        hits = [
            (i, v[i : i + 2])
            for i in range(len(v) - 5)
            if v[i : i + 2] * 3 == v[i : i + 6]
        ]
        if not hits:
            break
        i, p = hits[0]
        left = v[:i]
        print(f"offset {i:4d}   {p*3} -> {inv(p)*2}")
        roots.append(red(left + p + inv(left)))
        v = red(left + inv(p) * 2 + v[i + 6 :])
    assert v == "AAA" + core + "aaa" and cyc(v) == (core, 3) and len(roots) == 8
    assert red("".join(f * 5 for f in roots) + v) == w
    print(
        f"Free cancellation confirmed H = (8 fifth powers) AAA core aaa. Core length {len(core)}."
    )


def coefficient(word, target):
    a = [1] + [0] * len(target)
    for c in word:
        ix = range(len(target), 0, -1) if c.islower() else range(1, len(target) + 1)
        for j in ix:
            if target[j - 1] == c.upper():
                a[j] += a[j - 1] if c.islower() else -a[j - 1]
    return a[-1]


def iv(seq):
    return [-k for k in reversed(seq)]


def engel(j, i=0):
    if not j:
        return [i + 1]
    return iv(engel(j - 1, i)) + engel(j - 1, i + 1)


def spell(seq):
    return red(
        "".join(
            "A" * (abs(i) - 1) + (u if i > 0 else inv(u)) + "a" * (abs(i) - 1)
            for i in seq
        )
    )


sigma = [-5, -5, 4, 3, -4, 1, -4, -2, -1, 5, 5]
roots = [inv(spell(sigma)), red(u * 2 + "A"), red("a" + inv(u) * 3)]


def compare():
    d = iv(engel(4))
    p = (
        iv(sigma) * 5
        + [k for k in range(1, 6) for _ in range(2)]
        + [-k for k in range(5, 0, -1) for _ in range(3)]
    )
    v = red("".join(r * 5 for r in roots))
    assert spell(p) == v and spell(d) == w
    seq = d + iv(p)
    assert all(seq.count(i) == seq.count(-i) for i in range(1, 6))
    y = [0] * 5
    count = {(j, i): 0 for j in range(5) for i in range(j) if i + j <= 4}
    for k in seq:
        h = [comb(abs(k) - 1, j) for j in range(5)]
        sign = 1 if k > 0 else -1
        for j, i in count:
            count[j, i] += sign * y[j] * h[i] + (h[j] * h[i] if k < 0 else 0)
        y = [y[i] + sign * h[i] for i in range(5)]
    assert y == [0] * 5
    assert {p: x for p, x in count.items() if x} == {(3, 1): -1, (4, 0): -3}
    print("Exponents of [e_j,e_i] in H P^-1 through weight 22:", count)
    m = "A" * 7 + "B" * 6
    assert coefficient(w, m) == 1
    m += "A" * 3 + "B" * 6
    assert (coefficient(w, m), coefficient(v, m), coefficient(red(w + inv(v)), m)) == (
        78,
        81,
        -3,
    )
    print("Direct degree 22 word coefficients:", 78, 81, -3)


if __name__ == "__main__":
    direct()
    compare()
