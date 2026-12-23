"""codex-8e3d · #766. Four visible nonreversible occurrences for the literal J2.
Run from the root with python3 -B. Needs Node.js 20+. Derived with subagent threedirs.
"""

from collections import Counter
from functools import lru_cache as memo
from itertools import product, combinations, combinations_with_replacement
from math import comb
from pathlib import Path
import json
import subprocess
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")
sys.path.insert(0, "research/burnside-star/rank")
from Cut import image, inverse, compose, ZERO
from Three import (
    J2,
    F,
    SLOPES,
    W,
    Basis,
    fit,
    leading,
    solve,
    moments,
    action,
    sub,
    scale,
    kernel,
    norm_plane,
    matrix,
    inv,
    ACTIONS,
    RECT,
)

C, D = leading(J2)
B, words = fit(C, D)


def slope_test():
    def row(u, h, _):
        if not u:
            return (0, 0, 0)
        m1, m2 = moments(h)
        s = -m1 * pow(u, -1, 5) % 5
        t = -(m2 + u * u * s) * pow(2 * u, -1, 5) % 5
        return 1, s, t

    pairs = list(product(SLOPES, F))
    M = {(w, a): [row(*z) for z in action(W[0] * a + w)] for w, a in pairs}
    targets = [(c, sum(d) % 5, moments(d)[0]) for c, d in zip(C, D)]
    for i, t in enumerate(targets):
        # The second ratios M0(d)/c distinguish all directions of nonzero shift.
        assert sorted(M[w, 0][i][1] for w in SLOPES if M[w, 0][i][0]) == list(F)
    n = 0
    for v in combinations_with_replacement(pairs, 3):
        for i, t in enumerate(targets):
            b = Basis()
            for k in v:
                b.add(M[k][i])
            if b.add(t) is not None:
                break
        else:
            assert len({a for w, a in v if w == "b"}) >= 2
            n += 1
    assert n == 280


def comm(x, y):
    return x + y + inv(x) + inv(y)


R = W[0]
U, P = comm("a", R), comm("b", R)
V, H, Q = inv(comm("a", U)), comm("a", P), comm("b", P)
U = U + V
basis = [R, U, V, P, H, Q]


def col(w):
    return tuple(h for i, h in matrix(w))


def coords(cols, v):
    return solve([t + (x,) for t, x in zip(zip(*cols), v, strict=True)], len(cols))


K = list(map(col, basis))


def op(w):
    return coords(K, col(w))


def em(v):
    a, i, j, *_ = v
    return (4 - i + comb(a, 2)) % 5, (j + a * i + (1 - a) * comb(a, 2) + comb(a, 3)) % 5


def span_check():
    zero = (0,) * 6
    assert op(R) == (1, 0, 0, 0, 0, 0)
    for w in RECT:
        assert op(w)[0] == w.count("a") * w.count("b") % 5
    assert [op(comm("a", w)) for w in basis] == [
        (0, 1, 4, 0, 0, 0),
        (0, 0, 4, 0, 0, 0),
        zero,
        (0, 0, 0, 0, 1, 0),
        zero,
        zero,
    ]
    assert [op(comm("b", w)) for w in basis] == [
        (0, 0, 0, 1, 0, 0),
        (0, 0, 0, 0, 1, 0),
        zero,
        (0, 0, 0, 0, 0, 1),
        zero,
        zero,
    ]
    assert [op(w + "B") for w in words] == [
        sub(op(words[0] + "B"), sub(op(words[1] + "B"), op(words[0] + "B")), -a)
        for a in F
    ]
    assert [em(op(w + "B")) for w in words] == [(2, 1), (0, 2), (4, 1), (4, 1), (0, 0)]
    T = kernel()
    plane = norm_plane("b", T)
    red = lambda c: plane.reduce_row(c)[1]
    # Compute v0, v1 using (e,m)=(0,1),(1,1).
    v0, v1 = red(leading((inv(U) + V + "b") * 5)[0]), red(
        leading((inv(U) * 2 + V + "b") * 5)[0]
    )
    v1 = sub(v1, v0)
    cols = [v0, v1, *plane.values()]
    assert coords(cols, C) == (2, 0, 2, 2)
    assert coords(cols, B) == (3, 0, 0, 3)
    print("Columns", cols)

    def wr(w, i):
        return w * i if i <= 2 else inv(w) * (5 - i)

    for i, j in product(F, repeat=2):
        w = wr(U, i) + wr(V, j) + "b"
        assert op(w + "B") == (0, i, j, 0, 0, 0)
        assert all(not any(red(row)) for row in norm_plane(w, T).values())
        assert coords(cols, leading(w * 5)[0])[:2] == (j, j * (4 - i) % 5)
    # Delta D only depends on the elementwise products c times operator.
    K20 = [
        tuple(x * y % 5 for x, y in zip((t for t in v for _ in F), w))
        for v in cols
        for w in K[1:]
    ]
    b = Basis()
    for t in zip(*K20):
        b.add(t)

    def forces_zero(i):
        assert not any(b.reduce_row(tuple(int(j == i) for j in range(20)))[1])

    for i in [0, 1, 2, 3, 4, 5, 6]:
        forces_zero(i)
    for i in range(5, 10):
        b.add(tuple(int(j == i) for j in range(20)))
    for i in [15, 16]:
        forces_zero(i)
    for i in range(17, 20):
        b.add(tuple(int(j == i) for j in range(20)))
    assert len(b) == 20


def dot(x, y):
    return sum(i * j for i, j in zip(x, y)) % 5


def profiles():
    EM = [em(op(w + "B")) for w in words]
    sums = [x for x in product(F, repeat=3) if sum(x) % 5 == 2]
    for A in combinations_with_replacement(F, 3):
        if len(set(A)) == 1:
            continue
        L = [l for l in sums if dot(l, A) == 0]
        for x in sums:
            if dot(x, A) != 3 or dot(x, tuple(t * t for t in A)) != 2:
                continue
            for l in L:
                if any(c == d == 0 for c, d in zip(x, l)):
                    continue
                for s in product(range(1, 5), repeat=3):
                    m = tuple(c * pow(d, -1, 5) % 5 for c, d in zip(x, s))
                    for e in product(*[(0,) if c else F for c in x]):
                        u = tuple((EM[a][0] - b) % 5 for a, b in zip(A, e))
                        v = tuple(
                            (b - EM[a][1] - a * f) % 5 for a, b, f in zip(A, m, u)
                        )
                        if any(dot(P, Q) for P, Q in product([x, l], [u, v])):
                            continue
                        rows = tuple(zip(A, x, l, s, e, m))
                        if sorted(rows) == list(rows):
                            yield rows


def proj5(g):
    k, t = g
    return k, tuple((x - t[4]) % 5 for x in t)


def proj1(g):
    k, t = g
    return k, sum(t) % 5


def norm():
    out = [[] for _ in F]
    for z, (a, b) in enumerate(ACTIONS):
        x, y = ([(i, k, t + (0,)) for i, k, t in image(w)] for w in (a, b))
        d, e = x[0][0], y[0][0]
        if e == 0:
            continue
        r = d * pow(2 * e, -1, 5) % 5
        P = [(0, ZERO)] * 5
        for i in F:
            P[(i * e + e) % 5] = compose(P[(i * e) % 5], y[(i * e) % 5][1:])
        assert proj5(P[0]) == (0, ZERO)
        X = [compose(compose(P[i], x[i][1:]), inverse(P[(i + d) % 5])) for i in F]
        for t in F:
            Z = [X[(t - e * (j + r)) % 5] for j in F]
            A, B = Z[:2]
            if list(map(proj5, Z)) == list(
                map(proj5, [A, B, inverse(B), inverse(A), (0, ZERO)])
            ):
                k, f = proj1(A)
                l, g = proj1(B)
                det = k * g - l * f
                out[r].append((z, (k * det % 5, l * det % 5)))
                break
        else:
            raise AssertionError
    return out


def uv(c):
    return [solve([v + (c[z],) for z, v in rows], 2) for rows in norm()]


assert uv(C) == [(1, 4)] * 5 and uv(B) == [(3, 4)] * 5


def operators(prof):
    X, L = list(zip(*prof))[1:3]
    N = next(
        v for v in product(F, repeat=3) if any(v) and not dot(v, X) and not dot(v, L)
    )
    K = []
    for a, x, l, s, e, m in prof:
        row = list(KA[a])
        u, v = em(row)
        row[1] = (row[1] + u - e) % 5
        row[2] = (row[2] + m - v - a * (u - e)) % 5
        assert em(row) == (e, m)
        K.append(tuple(row))
    for tail in product(F, repeat=3):
        yield tuple(sub(row, (0, 0, 0) + tail, -t) for t, row in zip(N, K))


KA = [op(w + "B") for w in words]

# Read the literal word in the five wreath markings using the full HWW collector.
REL = json.loads(Path("research/burnside-pentagon/hww.json").read_text())


def target_rows():
    code = """
import {a,h,inv,mul,one} from './research/burnside-pentagon/collect.mjs'
const t = [a,h,inv(h),inv(a),one]
for(let r=0;r<5;r++) {
    let v=Array(5).fill(one),d=0
    for(const c of process.argv[1]) {
        if(c==='a'||c==='A') {
            const sign=c==='a'?1:-1
            d=(d+5-sign*r)%5
            v=v.map((w,i)=>mul(w,sign>0?t[(i+d)%5]:inv(t[(i+d)%5])))
            d=(d+5-sign*r)%5
        } else d=(d+(c==='b'?4:1))%5
    }
    if(d || v.some(w=>w.slice(1,4).some(Boolean)))throw Error('Target outside module')
    console.log(JSON.stringify(v.map(w=>Array.from(w.slice(4,15)))))
}
"""
    output = subprocess.check_output(
        ["node", "--input-type=module", "-e", code, J2], text=True
    )
    data = [json.loads(line) for line in output.splitlines()]
    assert len(data) == 5 and all(v[:2] == [1, 4] for rows in data for v in rows)
    return data


target = target_rows()


def proj(row):
    return tuple(row[:7] + [row[7], (row[9] - 2 * row[8]) % 5, row[10]])


def adjTable():
    out = {}
    for (j, i), tail in REL:
        if i >= 4:
            assert not any(proj([tail.count(t) for t in range(4, 15)]))
    for i in [1, 2, 3]:
        M = []
        for j in [4, 5, 6, 7, 8, 9, 10, 11, 13, 14]:
            row = [j] + next((tail for k, tail in REL if k == [j, i]), [])
            M.append(proj([row.count(t) for t in range(4, 15)]))
        out[i] = M
    return out


adj = adjTable()


def adj_powers(i):
    out = []
    rows = [tuple(int(j == k) for k in range(10)) for j in range(10)]
    for _ in F:
        out.append(
            [
                (j, [(k, c) for k, c in enumerate(row) if k != j and c])
                for j, row in enumerate(zip(*rows))
                if sum(row) > 1
            ]
        )
        rows = [[dot(t, v) for v in zip(*adj[i])] for t in rows]
    assert list(map(tuple, rows)) == [
        tuple(int(j == k) for k in range(10)) for j in range(10)
    ]
    return out


powers = list(map(adj_powers, (1, 2, 3)))


def act(val, u, p):
    x, y, z = val
    u = list(u)
    for T, a in zip(powers, (x, y, (z + p) % 5)):
        for j, row in reversed(T[a]):
            for k, c in row:
                u[j] += u[k] * c
            u[j] %= 5
    return u


def mul(L, R):
    x, y, z = L
    u, v, w = R
    return (x + u) % 5, (y + v) % 5, (z + w + y * u) % 5


def abc2(w, r):
    d = 0
    k = [(0, 0, 0)] * 5
    for letter in w:
        if letter.lower() == "a":
            t = 1 if letter == "a" else -1
            for i in F:
                x, y = [(t, 0), (0, t), (0, -t), (-t, 0), (0, 0)][(i + d - r * t) % 5]
                k[i] = mul(k[i], (x, y, 0))
            d -= 2 * r * t
        else:
            d += 1 if letter == "B" else -1
    assert d % 5 == 0
    return k


COL = [[abc2(w, r) for w in basis] for r in F]


@memo(None)
def combine(K, r):
    k = [(0, 0, 0)] * 5
    for i, n in enumerate(K):
        for _ in range(n):
            k = [mul(x, y) for x, y in zip(k, COL[r][i])]
    return k


def flat(q):
    return tuple(v for row in q for v in row[2:7]) + tuple(
        sum(t * i**k for i, t in enumerate(col)) % 5
        for k in range(2)
        for col in list(zip(*q))[7:]
    )


def vector(k, u, v, t):
    Q = [[u, v] + t[:5] + [0] * 3]
    for i in [0, 4, 3, 2]:
        Q.append(act(k[i], Q[-1], t[5] + i * t[6]))
    return flat([Q[0], *Q[:0:-1]])


@memo(None)
def generate(K, r, u, v):
    k = combine(K, r)
    base = vector(k, u, v, [0] * 7)
    return base, [
        sub(vector(k, u, v, [int(i == j) for j in range(7)]), base) for i in range(7)
    ]


@memo(None)
def good1(p, K, r):
    b = Basis()
    y = flat([proj(row) for row in target[r]])
    for (a, x, l, s, e, m), k in zip(p, K):
        base, rows = generate(k, r, (x + 2 * l) % 5, (3 * x - l) % 5)
        y = sub(y, base)
        for t in rows:
            b.add(t)
    return b.add(y) is None


def good(p, K, r):
    return good1(tuple((a, x, l, 0, 0, 0) for a, x, l, s, e, m in p), tuple(K), r)


def zspan():
    z = Basis()
    for w in RECT + [comm(x, y) for x, y in combinations(basis, 2)]:
        k = op(w)
        v = []
        for r in F:
            q = abc2(w, r)
            for col in list(zip(*q))[:2]:
                assert all(
                    (col[i] - 3 * col[i - 1] + 3 * col[i - 2] - col[i - 3]) % 5 == 0
                    for i in F
                )
            q0 = combine(k, r)
            assert all(s[:2] == t[:2] for s, t in zip(q, q0))
            d = [(s[2] - t[2]) % 5 for s, t in zip(q, q0)]
            assert all((d[i] - 2 * d[i - 1] + d[i - 2]) % 5 == 0 for i in F)
            v.extend([d[0], (d[1] - d[0]) % 5])
        z.add(tuple(v))
    assert len(z) == 5
    return list(z.values())


Z = zspan()


def checkjoint(K, pairs, tgt):
    b = Basis()
    y = tuple(t for r in F for t in flat([proj(row) for row in tgt[r]]))
    width = len(y) // 5
    for k, p in zip(K, pairs):
        bases, parts = zip(*(generate(k, r, *p[r]) for r in F))
        y = sub(y, sum(bases, ()))
        for r in F:
            for t in parts[r][:5]:
                b.add((0,) * (width * r) + t + (0,) * (width * (4 - r)))
        for v in Z:
            b.add(
                tuple(
                    n
                    for r in F
                    for n in sub(
                        scale(parts[r][5], v[2 * r]), parts[r][6], -v[2 * r + 1]
                    )
                )
            )
    before = len(b)
    return before, b.add(y)


# Cheap filter. H9,H10 sums do not depend on unknown initial F,H or
# class-two row lifts because their difference ambiguity is quadratic.
@memo(None)
def sums(k, r, u, v):
    base = vector(combine(k, r), u, v, [0] * 7)
    return sum(base[3:25:5]) % 5, sum(base[4:25:5]) % 5


def main():
    slope_test()
    span_check()
    cc = Counter()
    for p in profiles():
        cc["profiles"] += 1
        pairs = [((x + 2 * l) % 5, (3 * x - l) % 5) for a, x, l, s, e, m in p]
        for K in operators(p):
            cc["total"] += 1
            if any(
                tuple(
                    sum(z) % 5 for z in zip(*(sums(k, r, *q) for k, q in zip(K, pairs)))
                )
                != tuple(sum(z) % 5 for z in list(zip(*target[r]))[5:7])
                for r in F
            ):
                continue
            cc["sums"] += 1
            if not all(good(p, K, r) for r in F):
                continue
            cc["all"] += 1
            rank, pivot = checkjoint(K, [[q] * 5 for q in pairs], target)
            print("Joint rank and augmented rank", rank, rank + int(pivot is not None))
            assert rank == 75 and pivot is not None
    print(cc)
    assert cc == {"profiles": 131, "total": 16375, "sums": 2205, "all": 5}


if __name__ == "__main__":
    main()
