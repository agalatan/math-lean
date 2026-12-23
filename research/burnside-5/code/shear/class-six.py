# codex-8e3d, #752. Run from the root as in CLASS6.md. No third-party packages.
# Read HWW truncated through class 6 and the cyclotomic arithmetic in DerivedFive.py.
import json
import sys
import subprocess
from collections import Counter
from math import gcd
from pathlib import Path
from itertools import product
from functools import lru_cache

sys.path.insert(0, "research/burnside-star/rank")
from DerivedFive import S, token, determinant_norm, select_minor, cofactor

H = {
    (j, i): tuple(t for t in w if t <= 14)
    for (j, i), w in json.loads(Path("research/burnside-collision/checks/HWW.json").read_text())
    if j <= 14
}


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
    c = mul(power(x, -1), cnj(x, y))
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
        while n % 5 == 0:
            n //= 5
        if n == 1:
            break
        paths = paths[23:] + paths[:23]
    return n, v


def check_pc():
    # H has generators g2,...,g14. [H',H] is central if g14 is killed.
    H1 = set(range(2, 15))
    H2 = {5, 7, 8, 9, 10, 11, 12, 13, 14}
    H3 = {8, 10, 12, 13, 14}
    for i, j in product(H1, H1):
        u = set(comm((i,), (j,)))
        assert u <= H2
        if i in H2:
            assert u <= H3
        if i in H3:
            assert u <= {14}
        if i in H2 and j in H2:
            assert not u
    for r in range(1, 5):
        x = b
        y = cnj(b, power(a, r))
        assert comm(y, x, x, x) == power((14,), r * r)
        assert comm(y, x, y, y) == power((14,), -r * r)
        assert not comm(y, x, x, y) and not comm(y, x, y, x)
        assert all(set(comm(y, x, d, e)) <= {14} for d, e in product((x, y), repeat=2))
    g = {1: b, 2: a}
    for j, i in [
        (2, 1),
        (3, 1),
        (3, 2),
        (4, 1),
        (5, 1),
        (5, 2),
        (7, 1),
        (8, 1),
        (9, 1),
        (9, 2),
        (10, 1),
        (10, 2),
    ]:
        assert H[j, i] == (len(g) + 1,)
        g[len(g) + 1] = comm(g[j], g[i])
    assert [g[i] for i in range(11, 15)] == [(14,) * 3, (13,) * 3, (12,) * 2, (11,) * 2]
    print("H, pair commutators and swap checked")


def pairs():
    for coef in [(0, 0, 1)] + [(0, 1, j) for j in K] + [(k, 0, 0, 1, -1) for k in K]:
        n, v = gtest(zpair(coef), ss6)
        assert n == 1 and v <= 1
    print("6 cubic and 5 quartic pair patterns verified")


m = tuple(range(5, 15))


def dot(x, y):
    return sum(u * v for u, v in zip(x, y)) % 5


def vector(w):
    assert set(w) <= set(m)
    return tuple(w.count(j) for j in m)


def substitute(x, y):
    g = {1: x, 2: y}
    for j, i in [
        (2, 1),
        (3, 1),
        (3, 2),
        (4, 1),
        (5, 1),
        (5, 2),
        (7, 1),
        (8, 1),
        (9, 1),
        (9, 2),
        (10, 1),
        (10, 2),
    ]:
        assert H[j, i] == (len(g) + 1,)
        g[len(g) + 1] = comm(g[j], g[i])
    return [vector(g[i]) for i in m]


def transform(act, axis):
    # Matrix multiplication with base-256 digits. No coordinate sum
    # can exceed 10*4*4 = 160. The normalizing scalar is constant here.
    assert all(x == 0 for x in act[axis][:axis])
    scale = pow(act[axis][axis], -1, 5)

    def table(h):
        return {
            bytes(t): int.from_bytes(
                bytes(scale * dot(t, col[h : h + 5]) % 5 for col in act), "little"
            )
            for t in product(K, repeat=5)
        }

    L, R = table(0), table(5)
    mod = bytes(i % 5 for i in range(256))
    return lambda e: (L[e[:5]] + R[e[5:]]).to_bytes(10, "little").translate(mod)


def move(act, c):
    d = tuple(dot(col, c) for col in act)
    v = d[-1] or d[-2]
    assert v
    return tuple(x * pow(v, -1, 5) % 5 for x in d)


def reps():
    aa = [vector(cnj((j,), a)) for j in m]
    bb = [vector(cnj((j,), b)) for j in m]
    acts = [
        aa,
        bb,
        substitute(a, power(b, 2)),
        substitute(power(a, -1), b),
        substitute(mul(a, b), b),
    ]
    bs = [cnj(b, power(a, r)) for r in K]
    marks = [vector(comm(bs[1], bs[0], x)) for x in bs[:2]]

    def good(c):
        return bool(c[-1] or any(dot(c, f) for f in marks))

    actions = {1: [transform(t, 9) for t in acts], 0: [transform(t, 8) for t in acts[:4]]}
    seen = set()
    for pre in product(K, repeat=7):
        # Fix chi14=1, or chi11=chi14=0 and chi13=1 after swapping.
        for c in [pre + (u, v, 1) for u, v in product(K, K)] + [pre + (u, 1, 0) for u in K]:
            if c[-1] == 0 and c[-4]:
                continue
            c = bytes(c)
            if c in seen:
                continue
            orb = [c]
            seen.add(c)
            for e in orb:
                for act in actions[c[-1]]:
                    d = act(e)
                    assert d[-1] == c[-1] and (d[-1] or (d[-2] == 1 and not d[-4]))
                    if d not in seen:
                        seen.add(d)
                        orb.append(d)
            for e in orb:
                d = e
                for _ in range(4):
                    if not good(d):
                        break
                    d = move(aa, d)
                else:
                    yield tuple(e)
                    break
            else:
                raise AssertionError(c)
    assert len(seen) == 5**9 + 5**7
    print("S characters", len(seen))


# S=<g5,...,g14> abelian normal in H. Left cosets for H/S have coordinates 2,3,4.
@lru_cache(None)
def tables():
    s = m
    assert all(not comm((i,), (j,)) for i, j in product(s, s))
    assert all(set(comm((i,), (j,))) <= set(s) for i in s for j in range(2, 15))
    result = []
    for i in K:
        x = cnj(b, power(a, i))
        table = []
        for u, v, w in product(K, repeat=3):
            y = mul(x, (2,) * u, (3,) * v, (4,) * w)
            assert set(y) <= set(s + (2, 3, 4))
            dst = 25 * y.count(2) + 5 * y.count(3) + y.count(4)
            table.append((dst, tuple(y.count(j) for j in s)))
        assert sorted(t for t, w in table) == list(range(125))
        result.append(table)
    return result


def matrices(c):
    perms = [[(t, dot(c, w)) for t, w in tab] for tab in tables()]

    # Fixed vectors u_j for the three inner generators, in an affine gauge
    # with the first two generators fixing the origin.
    def columns():
        for j in range(1, 4):
            seen = set()
            for i in range(125):
                if i in seen:
                    continue
                v = []
                r = i
                e = 0
                for _ in K:
                    assert r not in seen
                    seen.add(r)
                    v.append((r, e))
                    r, k = perms[j][r]
                    e = (e + k) % 5
                assert (r, e) == (i, 0)
                yield j, v

    basis = list(columns())
    assert len(basis) == 75
    rows = []
    for s in (1, 2, 3, 4):
        block = [bytearray(75) for _ in range(125)]
        for h, (j, v) in enumerate(basis):
            for r, e in v:
                assert not block[r][h]
                block[r][h] = 1 + e
                for l in range(j + 1, 5):
                    for _ in range(s):
                        r, k = perms[l][r]
                        e = (e + k) % 5
                assert not block[r][h]
                block[r][h] = 6 + e
        assert all(row.count(0) == 69 for row in block)
        rows.extend(block)
    return rows


def select(rows):
    piv = {}
    co = [0] + [pow(3, j, 11) for j in K] + [-pow(3, j, 11) % 11 for j in K]
    chosen = []
    for row in rows:
        v = [co[u] for u in row]
        for i, w in piv.items():
            if v[i]:
                a = v[i]
                v = [(x - a * y) % 11 for x, y in zip(v, w)]
        if any(v):
            i = next(i for i, t in enumerate(v) if t)
            s = pow(v[i], -1, 11)
            piv[i] = [x * s % 11 for x in v]
            chosen.append(row)
            if len(chosen) == 75:
                return chosen
    raise AssertionError("rank below 75")


PRIMES = [(90000121, 29388000), (90000221, 36265199), (90000241, 31092761), (90000301, 34500325)]


def norm(proc, chosen):
    proc.stdin.write(b"".join(chosen))
    proc.stdin.flush()
    residues = list(map(int, proc.stdout.readline().split()))
    assert len(residues) == 16
    # Recover coefficients mod Phi_5 by subtracting coefficient 4.
    x = [0] * 4
    mod = 1
    for h, (p, z) in enumerate(PRIMES):
        ds = [0] + residues[4 * h : 4 * h + 4]
        for i in range(4):
            a = sum(ds[j] * (pow(z, -i * j, p) - pow(z, j, p)) for j in range(1, 5)) * pow(5, -1, p)
            x[i] += mod * ((a - x[i]) * pow(mod, -1, p) % p)
        mod *= p
    assert mod**2 > 16 * 6**75
    coeff = tuple(u if u * 2 < mod else u - mod for u in x)
    assert all(u * u <= 4 * 6**75 for u in coeff)
    v = cofactor(coeff)[1]
    assert v > 0
    return v


def degrees():
    # mu nonzero on gamma_6, up to scaling. Work on B if mu([5,4])!=0,
    # and on the whole of gamma_3 modulo [gamma_3,gamma_3] otherwise.
    counts = Counter()
    weights = Counter()
    for z in product(K, repeat=4):
        if not any(z) or next(v for v in z if v) != 1:
            continue
        x, y, t, u = z
        small = (y + 2 * t) % 5 != 0
        ker = [
            (i, j)
            for i, j in product(K, repeat=2)
            if (i or j) and (i * x + j * y) % 5 == (i * t + j * u) % 5 == 0
        ]
        assert len(ker) in (0, 4)

        def delta(i, j, k):
            h = mul(power(a, i), power(b, j), power((3,), k))
            return [
                [comm((l,), h).count(r) for r in range(6, 15)] for l in range(6 if small else 4, 9)
            ]

        if ker:
            assert any((3 * x, (4 * y + 2 * t) % 5, 4 * u))
            shifts = [delta(*ker[0], k) for k in K]
        else:
            shifts = [delta(0, 0, 1)]

        for pre in product(K, repeat=2 if small else 5):
            ch = (0, 0, 0) * int(small) + pre + z
            stable = any(all(dot(ch, row) == 0 for row in rows) for rows in shifts)
            degree = (625 if small else 125) // (5 if stable else 1)
            weights[small, degree] += 625 if small else 25
    for (small, d), v in weights.items():
        assert v % d == 0
        counts[d] += 4 * (v // d) * ((625 if small else 125) // d)
    assert counts == {125: 94880, 625: 11800, 25: 3000}
    assert sum(k * k * v for k, v in counts.items()) == 5**14 - 5**10
    # The index-125 subgroup generated by 3,4,6,...,14.
    fixed = []
    for i, j, s in product(K, repeat=3):
        h = mul((1,) * i, (2,) * j, (5,) * s)
        y = cnj((3,), h)
        if not set(y) & {1, 2, 5}:
            fixed.append((y.count(12) + 3 * y.count(13)) % 5)
    assert len(fixed) == 25 and fixed.count(0) == 9
    print("Exact-class-six degrees", counts, "projection rank", 20 + fixed.count(0))


def depth():
    # Weight of the extra coordinate of the length-six quotient in S162.
    swaps = {
        (j, i): l
        for (j, i), l in json.loads(Path("research/burnside-collision/checks/HWW.json").read_text())
    }
    tails = json.loads(Path("research/burnside-5/code/membership/original/tails.json").read_text())
    assert not any(l for (j, i), l in swaps.items() if i >= 11)
    w = {1: 1, 2: 1}
    for j in range(3, 35):
        w[j] = max(w[h] + w[i] for (h, i), l in swaps.items() if j in l)
        assert any(
            l == [j] and w[h] + w[i] == w[j] and tails.get(f"{h},{i}", "0")[-1] == "0"
            for (h, i), l in swaps.items()
        )
    assert w[25] == 9 and not swaps.get((25, 1)) and tails["25,1"][-1] == "1"
    for k, v in tails.items():
        if v[-1] != "0":
            j, i = map(int, k.split(","))
            assert j > i and w[j] + w[i] <= 10
    print("Coordinate 33 has weight 10")


def verify(cs):
    assert len({p for p, z in PRIMES}) == 4
    for p, z in PRIMES:
        assert all(p % d for d in range(2, 10001))
        assert 1 < z < p and pow(z, 5, p) == 1
    counts = Counter()
    with subprocess.Popen([sys.argv[1]], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
        proc.stdin.write((" ".join(f"{p} {z}" for p, z in PRIMES) + "\n").encode())
        for c in cs:
            rows = matrices(c)
            n = 0
            for i in range(12):
                n = gcd(n, norm(proc, select(rows)))
                while n % 5 == 0:
                    n //= 5
                if n == 1:
                    break
                rows = rows[137:] + rows[:137]
            assert n == 1, (c, n)
            counts[i + 1] += 1
        proc.stdin.close()
        result = proc.wait()
        assert result == 0
    assert counts == {2: 290, 3: 60, 4: 21, 5: 9, 6: 3, 7: 1, 8: 1, 9: 1, 11: 1}
    print("Orbits by number of minors", counts)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    degrees()
    depth()
    check_pc()
    pairs()
    cs = list(reps())
    assert len(cs) == 387
    print("Orbits", len(cs))
    verify(cs)
