# codex-8e3d · #762. See DEGREE125.md. Class-nine character enumeration.
from pathlib import Path
from functools import lru_cache
import json, itertools
import sys
import subprocess
from collections import Counter
from math import gcd

sys.path.insert(0, "research/burnside-star/rank")
from DerivedFive import cofactor

hfile = Path("research/burnside-collision/checks/HWW.json")
H = {tuple(k): tuple(t for t in s if t <= 28) for k, s in json.loads(hfile.read_text())}

# g9,...,g28 commute. To append g_i after this abelian tail, collect g_i
# through the prefix, then add all contributions of the conjugated tail.


@lru_cache(maxsize=5000)
def insert(w, i):
    if not w or w[-1] < i:
        return w + (i,)
    if w[-1] == i:
        return w[:-4] if w[-4:] == (i, i, i, i) else w + (i,)
    if w[-1] >= 9:
        v = list(w)
        tail = [0] * 29
        while v and v[-1] >= 9:
            j = v.pop()
            tail[j] += 1
            for a in H.get((j, i), ()):
                tail[a] += 1
        if i <= 8:
            v = list(insert(tuple(v), i))
            while v and v[-1] >= 9:
                tail[v.pop()] += 1
        else:
            tail[i] += 1
        return tuple(v) + tuple(a for a in range(9, 29) for _ in range(tail[a] % 5))
    return mul(insert(w[:-1], i), (w[-1],), H.get((w[-1], i), ()))


def mul(x, *ws):
    for w in ws:
        for i in w:
            x = insert(x, i)
    return x


def power(x, n):
    return mul((), *(n % 5 * [x]))


def cnj(x, y):
    return mul(power(y, -1), x, y)


# Collect [x,y] by solving yx [x,y] = xy from left to right.


def comm(x, y, *zs):
    xy, yx = mul(x, y), mul(y, x)
    out = []
    for i in range(1, 29):
        c = (xy.count(i) - yx.count(i)) % 5
        if c:
            yx = mul(yx, (i,) * c)
            out.extend((i,) * c)
    assert yx == xy
    return comm(tuple(out), *zs) if zs else tuple(out)


K = range(5)
S = tuple(i for i in range(1, 29) if i not in (2, 5, 8))


def group(p, q, r, s):
    L = [(1,) + (5,) * p + (8,) * q, (3,) + (5,) * r + (8,) * s] + [(i,) for i in S[2:]]
    return L


# Echelon form for all linear characters on U with c28=1, c23…27=0.
@lru_cache(maxsize=125)
def chars(p, q, r, s):
    A = {}

    def add(w, d=0):
        a = {k: w.count(k) for k in set(w)}
        assert set(a) <= set(S[2:])
        for i in S:
            if not a.get(i, 0):
                continue
            if i in A:
                t = 5 - a[i]
                for k, v in A[i][0].items():
                    a[k] = (a.get(k, 0) + t * v) % 5
                d = (d + t * A[i][1]) % 5
            else:
                t = pow(a[i], -1, 5)
                A[i] = ({k: (t * v) % 5 for k, v in a.items() if v % 5}, t * d % 5)
                return True
        return d == 0

    for i in range(23, 29):
        add((i,), int(i == 28))
    L = group(p, q, r, s)
    for i, x in enumerate(L):
        for y in L[:i]:
            if x[0] >= 9 and y[0] >= 9:
                continue
            if not add(comm(x, y)):
                return None
    return A


def parameters():
    for p, q, s in itertools.product(K, repeat=3):
        c = chars(p, q, 0, s)
        if c is not None:
            yield p, q, 0, s


def characters(m):
    c = chars(*m)
    assert c and [i for i in S if i not in c] == [1, 3, 7, 10, 14]
    for i, j, k in itertools.product(K, repeat=3):
        a = [0] * 29
        a[1] = i
        a[3] = j
        a[7] = k
        for x in sorted(c, reverse=True):
            d, b = c[x]
            a[x] = (b - sum(a[y] * v for y, v in d.items())) % 5
        yield tuple(a)


# Given y and w with yU=wU, return the U-generator exponents of y^-1 w.
def strip(y, w, m):
    L = group(*m)
    cc = [0] * 29
    for j, x in zip(S[:2], L[:2]):
        cc[j] = (w.count(j) - y.count(j)) % 5
        for _ in range(cc[j]):
            y = mul(y, x)
    assert y.count(5) == w.count(5) and y.count(8) == w.count(8), (m, y, w)
    for j in S[2:]:
        cc[j] = (w.count(j) - y.count(j)) % 5
        if cc[j]:
            y = mul(y, (j,) * cc[j])
    assert y == w
    return tuple(cc)


@lru_cache(maxsize=1)
def generators():
    return [cnj((1,), (2,) * u) for u in K]


# Column data of B_i on Ind_U^H c before evaluating the character.
def phase_table(m):
    p, q, r, s = m
    T = [(5,) * x + (8,) * y for x, y in itertools.product(K, repeat=2)]
    W = generators()

    def step(z, t):
        w = mul(z, t)
        x = (w.count(5) - p * w.count(1) - r * w.count(3)) % 5
        y = (w.count(8) - q * w.count(1) - s * w.count(3)) % 5
        k = 5 * x + y
        return k, strip(T[k], w, m)

    return [[step(z, t) for t in T] for z in W]


def maps(T, c):
    return [[(k, sum(x * y for x, y in zip(row, c)) % 5) for k, row in z] for z in T]


def cases():
    P = list(parameters())
    assert P == [
        (p, q, 0, s) for p, q, s in itertools.product(K, repeat=3) if (p + s) % 5 < 2
    ]
    for m in P:
        T = phase_table(m)
        for c in characters(m):
            yield maps(T, c)


def checks():
    # The tail commutes. On H the four indicated coordinates are additive.
    for (j, i), w in H.items():
        if i >= 9:
            assert not w
        if 2 not in (i, j):
            assert not {1, 3, 5, 8}.intersection(w)
    assert H[3, 2] == (5,) and H[5, 2] == (8,)
    assert H[14, 5] == H[10, 8] == (28,) * 4 and not H.get((14, 8))
    assert H[3, 1] == (4,) and H[5, 1] == (7,)
    assert all(not set(w).intersection({5, 8}) for (j, i), w in H.items() if i >= 3)


PRIMES = [
    [200000051, 155104844],
    [200000081, 43338265],
    [200000131, 134501231],
    [200000161, 94438151],
    [200000201, 102484911],
    [200000221, 179424585],
    [200000321, 186362330],
    [200000431, 37655324],
    [200000491, 190828043],
    [200000531, 51458267],
    [200000551, 140072270],
]


def norm9(proc):
    residues = list(map(int, proc.stdout.readline().split()))
    assert len(residues) == 44
    x = [0] * 4
    mod = 1
    for h, (p, z) in enumerate(PRIMES):
        ds = [0] + residues[4 * h : 4 * h + 4]
        for i in range(4):
            a = sum(
                ds[j] * (pow(z, -i * j, p) - pow(z, j, p)) for j in range(1, 5)
            ) * pow(5, -1, p)
            x[i] += mod * ((a - x[i]) * pow(mod, -1, p) % p)
        mod *= p
    assert mod > 4 * 50**50
    coeff = tuple(u if u * 2 < mod else u - mod for u in x)
    assert all(abs(u) <= 2 * 50**50 for u in coeff)
    v = cofactor(coeff)[1]
    assert v > 0
    return v


def verify9():
    assert len({p for p, z in PRIMES}) == 11
    for p, z in PRIMES:
        assert all(p % d for d in range(2, 15001))
        assert 1 < z < p and pow(z, 5, p) == 1
    hist = Counter()
    with subprocess.Popen(
        [sys.argv[1]], stdin=subprocess.PIPE, stdout=subprocess.PIPE
    ) as proc:
        proc.stdin.write((" ".join(f"{p} {z}" for p, z in PRIMES) + "\n").encode())
        for n, W in enumerate(cases()):
            line = (
                " ".join(str(x) for L in W for pair in L for x in pair) + "\n"
            ).encode()
            proc.stdin.write(line)
            g = 0
            for i in range(40):
                proc.stdin.flush()
                g = gcd(g, norm9(proc))
                while g % 5 == 0:
                    g //= 5
                proc.stdin.write(b"0\n" if g == 1 else b"1\n")
                if g == 1:
                    break
            assert g == 1, (n, g)
            hist[i + 1] += 1

        proc.stdin.close()
        assert proc.wait() == 0
    assert hist == {2: 5251, 3: 727, 4: 184, 5: 56, 6: 21, 7: 7, 8: 3, 13: 1}
    print("Class nine: cases by number of minors", hist)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    checks()
    verify9()
