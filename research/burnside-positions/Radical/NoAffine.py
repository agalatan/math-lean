"""codex-2f29. A sparse separating functional, no external packages."""
from collections import Counter
from functools import lru_cache

caps = Counter(x=5, y=2, z=1)
support = {
    1: "zyxxxx xyzyxxx xzyxxxx zxyxxxx zxyxyxx xxyxzyxx xxzxyxyx "
       "xyxzxyxx xyzyxxxx xzxyyxxx xzyxxyxx",
    2: "zyyxxxx xyyxzxxx xyzxxyxx xyzxyxxx xzxxyyxx xzxyxyxx "
       "xzyxyxxx xzyyxxxx yxyxxzxx yxzxyxxx zxxxyyxx zxyyxxxx",
    3: "zyxyxxx xyyxxzxx yxyxzxxx yxzxxyxx zxxyyxxx zyxxxyxx zyxyxxxx",
    4: "xyzxyxx xzxyxxx xxyxzxyx xxzyxyxx xyxzyxxx zxyxxyxx zxyxyxxx zyxxyxxx",
}
f = {w: c for c, ws in support.items() for w in ws.split()}
assert len(f) == 38
assert all(not (Counter(w) - caps) for w in f)


def words(w=""):
    yield w
    for s, m in caps.items():
        if w.count(s) < m:
            yield from words(w+s)


@lru_cache(maxsize=16384)
def count(t, w):
    """Coefficient of t in the expansion of the group word w."""
    a = [1] + [0]*len(t)
    for s in w:
        for i in range(len(t), 0, -1):
            if t[i-1] == s:
                a[i] = (a[i] + a[i-1]) % 5
    return a[-1]


def verify():
    # For each possible outside context p,q, restrict f to the functional t ↦ f(ptq).
    contexts = {}
    for w, c in f.items():
        for i in range(len(w)+1):
            for j in range(i, len(w)+1):
                contexts.setdefault((w[:i], w[j:]), []).append((w[i:j], c))
    mids = {t for terms in contexts.values() for t, _ in terms}
    roots = list(words())
    for w in roots:
        power = {t: count(t, w*5) - (not t) for t in mids}
        corner = {}
        for t in mids:
            if "z" in t:
                a, b = t.split("z")
                corner[t] = (count(a, w) - (not a)) * sum(count(b, w*i) for i in range(5))
            else:
                corner[t] = 0
        for row in (power, corner):
            for (p, q), terms in contexts.items():
                assert sum(c*row[t] for t, c in terms) % 5 == 0, (w, p, q)

    def test(a, b):
        return f.get("x" + a + "z" + b + "xxxx", 0)

    lie = (test("y", "") - test("", "y")) % 5
    affine = sum((2**i)*((-2)**j)*test("y"*i, "y"*j)
                 for i in range(2) for j in range(3)) % 5
    even = (test("yy", "") - test("", "yy")) % 5
    assert (lie, affine, even) == (4, 2, 3)
    print(f"{len(f)} terms, {len(roots)} roots, {len(contexts)} contexts")
    print(f"Lie derivative {lie}, affine conjugate {affine}, even derivative {even}")


if __name__ == "__main__":
    verify()
