# codex-8e3d · #762. See DEGREE125.md. Run from the repository root.
import json
from pathlib import Path
import sys
import subprocess
from collections import Counter
from itertools import product
from math import gcd
from functools import lru_cache

sys.path.insert(0, "research/burnside-star/rank")
from DerivedFive import S, token, select_minor, determinant_norm

K = range(5)
FULL = {
    tuple(k): tuple(w)
    for k, w in json.loads(
        Path("research/burnside-collision/checks/HWW.json").read_text()
    )
}
L = [
    [],
    [1, 2],
    [3],
    [4, 5],
    [6, 7, 8],
    [9, 10],
    [11, 12, 13, 14],
    [15, 16, 17, 18],
    list(range(19, 23)),
    list(range(23, 29)),
    list(range(29, 32)),
    [32, 33],
    [34],
]


def rank(m):
    a = [list(r) for r in m]
    b = 0
    for i in range(len(a[0])):
        k = next((k for k in range(b, len(a)) if a[k][i] % 5), None)
        if k is None:
            continue
        a[k], a[b] = a[b], a[k]
        for j in range(b + 1, len(a)):
            h = a[j][i] * pow(a[b][i], -1, 5) % 5
            a[j] = [(t - h * u) % 5 for t, u in zip(a[j], a[b])]
        b += 1
    return b


def graded():
    weights = {j: r for r, l in enumerate(L) for j in l}
    for (j, i), w in FULL.items():
        assert j > i and all(weights[k] >= weights[j] + weights[i] for k in w)
    for t in range(3, 35):
        assert any(
            w == (t,) and weights[j] + weights[i] == weights[t]
            for (j, i), w in FULL.items()
        )
    for r in range(7, 13):
        small = []
        bounds = Counter()
        lines = set()
        for t in product(K, repeat=len(L[r])):
            if not any(t) or next(e for e in t if e) != 1:
                continue
            val = dict(zip(L[r], t))

            def entry(j, i):
                if i > j:
                    return -entry(i, j) % 5
                return sum(val.get(k, 0) for k in FULL.get((j, i), ())) % 5

            matrices = [
                [[entry(j, i) for j in L[r - d]] for i in L[d]]
                for d in range(1, r // 2 + 1)
            ]
            rr = [rank(a) for a in matrices]
            if r % 2 == 0:
                assert rr[-1] % 2 == 0
                rr[-1] //= 2
            bounds[sum(rr)] += 1
            if sum(rr) > 3:
                continue
            small.append(t)
            if r == 7:
                assert rr == [2, 1, 0]
            else:
                assert r == 9 and rr == [1, 0, 1, 1]
                u, v = matrices[0]
                line = next(
                    (a, b)
                    for a, b in [(1, k) for k in K] + [(0, 1)]
                    if all((a * x + b * y) % 5 == 0 for x, y in zip(u, v))
                )
                lines.add(line)
                if line == (1, 0):
                    assert t == (0, 0, 0, 0, 0, 1)
                    assert [
                        [i for i, row in zip(L[d], m) if not any(row)]
                        for d, m in enumerate(matrices, 1)
                    ] == [[1], [3], [4], [6, 7]]
        if r == 7:
            assert set(small) == {(1, 2, t, 3 * t % 5) for t in K} | {(0, 0, 1, 3)}
        if r == 9:
            assert len(small) == len(lines) == 6
        print("Class", r, "exponents of degree bounds", sorted(bounds.items()))


H = {k: tuple(t for t in w if t <= 18) for k, w in FULL.items() if k[0] <= 18}


@lru_cache(maxsize=90000)
def insert(w, i):
    if not w or w[-1] < i:
        return w + (i,)
    if w[-1] == i:
        return w[:-4] if w[-4:] == (i, i, i, i) else w + (i,)
    j = w[-1]
    u = insert(w[:-1], i)
    return mul(u, (j,) + H.get((j, i), ()))


def mul(x, *ws):
    for w in ws:
        for i in w:
            x = insert(x, i)
    return x


def power(x, n):
    return mul((), *(n % 5 * [x]))


def cnj(x, y):
    return mul(power(y, -1), x, y)


def comm(x, y, *zs):
    xy, yx = mul(x, y), mul(y, x)
    ans = []
    for i in range(1, 19):
        t = (xy.count(i) - yx.count(i)) % 5
        if t:
            yx = mul(yx, (i,) * t)
            ans.extend((i,) * t)
    assert xy == yx
    c = tuple(ans)
    return comm(c, *zs) if zs else c


a = (1,)
b = (2,)
K = range(5)


def pathsfor(ss):
    for s, t in ss:
        for x0, y0 in product(K, repeat=2):
            x, y = x0, y0
            path = []
            for _ in K:
                x = (x + s) % 5
                p = token(x, y)
                y = (y + t) % 5
                q = token(x, y)
                if p:
                    path.append(-p)
                if q:
                    path.append(q)
            yield tuple(path)


def zpair(c):
    return [0] + [
        sum(
            jj * i**e * j**f
            for jj, (e, f) in zip(c, ((1, 1), (2, 1), (1, 2), (3, 1), (1, 3), (2, 2)))
        )
        % 5
        for i, j in product(range(1, 5), repeat=2)
    ]


ss6 = [(s, t) for s, t in product((1, 2), S) if s + abs(t) <= 3]


def gtest(z, ss):
    paths = list(pathsfor(ss))
    n = 0
    for v in range(10):
        n = gcd(n, determinant_norm(z, select_minor(z, paths)))
        assert n > 0
        while n % 5 == 0:
            n //= 5
        if n == 1:
            break
        paths = paths[23:] + paths[:23]
    return n, v


def eval7(w, k):
    return ((w.count(15) + 2 * w.count(16)) * k + w.count(17) + 3 * w.count(18)) % 5


def checks():
    # Lower central series inclusions for H and swap on the top layer.
    hs = [
        set(range(2, 19)),
        {5, *range(7, 19)},
        {8, 10, *range(12, 19)},
        set(range(14, 19)),
        set(),
    ]
    for layer, below in zip(hs, hs[1:]):
        for j, i in product(layer, hs[0]):
            assert set(H.get((max(j, i), min(j, i)), ())) <= below
    g = {1: b, 2: a}
    for j in range(3, 19):
        k, l = next((k, l) for (k, l), w in H.items() if w == (j,))
        g[j] = comm(g[k], g[l])
    assert [g[j] for j in range(15, 19)] == [
        (17,) * 3,
        (17,) * 4 + (18,) * 4,
        (15,) * 2,
        (15,) * 3 + (16,) * 4,
    ]
    for k in K:
        for (j, i), w in H.items():
            if i >= 4:
                assert eval7(w, k) == 0
                assert tuple(t for t in w if t < 15) == (
                    (12, 13, 13) if (j, i) == (5, 4) else ()
                )
        for j, i, v in [
            (14, 1, 3),
            (14, 2, 0),
            (14, 3, 0),
            (13, 2, 1),
            (13, 3, 0),
            (10, 3, 2),
        ]:
            w = H.get((j, i), ())
            assert set(w) <= hs[3] and eval7(w, k) == v


def pairs7(bs):
    forms = set()
    x = bs[3]
    for i in [0, 1, 2, 4]:
        y = bs[i]
        assert comm(y, x, x, y) == comm(y, x, y, x)
        ws = [comm(y, x, u, v) for u, v in [(x, x), (x, y), (y, y)]]
        assert all(min(w, default=14) >= 14 for w in ws)
        for k in K:
            f, h, g = [eval7(w, k) for w in ws]
            assert (f * g - h * h) % 5
            forms.add((f, h, g))
    counts = Counter()
    for (f, h, g), t in product(sorted(forms), K):
        d, v = gtest(zpair((t, 0, 0, -f, -g, h)), ss6)
        assert d == 1
        counts[v + 1] += 1
    print("Pair forms", sorted(forms), "minors", counts)


def rows7(bs):
    reps = [(2,) * i + (3,) * j for i, j in product(K, repeat=2)]
    for xi, X in enumerate(bs):
        for m, t in enumerate(reps):
            u = mul(X, t)
            k = ((m // 5 + 1) % 5) * 5 + (m % 5 + xi) % 5
            w = mul(power(reps[k], -1), u)
            assert min(w, default=4) >= 4 and mul(reps[k], w) == u
            z = [w.count(i) for i in (4, 5, 6, 7, 8, 9, 11)]
            yield [k, eval7(w, 0), *z, (w.count(15) + 2 * w.count(16)) % 5]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    graded()
    checks()
    bs = [cnj(b, power(a, r)) for r in K]
    pairs7(bs)
    data = "".join(" ".join(map(str, row)) + "\n" for row in rows7(bs))
    subprocess.run([sys.argv[1]], input=data, text=True, check=True)
