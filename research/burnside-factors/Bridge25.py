"""codex-2f29, task 385. Shared words and right-coset certificates.
Run python3 -B Bridge25.py for the direct norm calculation or
python3 -B Bridge25.py /path/to/BridgeModule.log for the matrix route.
"""

import sys
from collections import deque, Counter
from TwistedPowers import J, theta, rho, reduced, inv, free, replay

if not __debug__:
    raise RuntimeError("Enable assertions")


def apply(sigma, w, n):
    for _ in range(n):
        w = reduced(sigma(w))
    return w


t = "aabAB"
Y = ("baBAAbaBaBAbaBaBAbbAbabaBAA", "aaBaBABABabbaBAbAbbAB")
D = [apply(theta, t, i) for i in range(5)]
R = [reduced(rho(s)) for s in D]


# A true return from this routine checks an identity using only conjugate fifth powers.
def verify(z):
    z = reduced(z)
    while z and z[0] == inv(z[-1]):
        z = z[1:-1]
    if not z:
        return True
    for i in range(len(z)):
        w = reduced(z[i:] + z[:i])
        if len(w) < len(z) and verify(w):
            return True
        for k in range(1, len(w) * 2 // 5 + 1):
            r = w[:k] * 5
            j = 0
            while j < min(len(w), len(r)) and w[j] == r[j]:
                j += 1
            if 2 * j > len(r) and verify(inv(r[j:]) + w[j:]):
                return True
    return False


def subst(s, p):
    d = dict(zip("abcdex", s + [J]))
    return "".join(inv(d[c.lower()]) if c.isupper() else d[c] for c in p)


for c in "ab":
    replay(rho(theta(rho(theta(c)))), c)
left = ["aaBC", "aXedccBCDDEx"]
right = ["xedCCX", "xdccbaBBCDEX"]
for y, p, q in zip(Y, left, right):
    assert verify(subst(D, p) + inv(y))
    assert verify(subst(R, q) + inv(y))
print("Both shared words verified on both sides.")

S = [w.replace("x", "").replace("X", "") for w in left + right]
extras = ["a" * i + "A" + c + "A" * i for i in range(3) for c in "bcde"]


def matrix_check(filename):
    # Read differences T-1,H_1-1,...,H_4-1 on the universal 98-dimensional module.
    N = 98
    I = {(i, i): 1 for i in range(N)}
    ops = [{} for _ in range(5)]
    count = [0] * 5
    with open(filename) as log:
        lines = log.read().splitlines()
    assert "marks 5 cutoff 8 columns 19533 dimension 98 layers 1 1 1 5 10 20 30 20 10" in lines
    assert "Next layer: 50 of 50 eliminated" in lines
    for line in lines:
        if not line.startswith("operator "):
            continue
        _, num, row = line.split()
        assert len(row) == N
        i = int(num) - 1
        assert 0 <= i < 5 and set(row) <= set("01234")
        for j, c in enumerate(row):
            if c != "0":
                ops[i][count[i], j] = int(c)
        count[i] += 1
    assert count == [N] * 5

    def add(A, B, c=1):
        D = A.copy()
        for pos, b in B.items():
            D[pos] = (D.get(pos, 0) + c * b) % 5
            if not D[pos]:
                del D[pos]
        return D

    def mul(A, B):
        rows = {}
        for (i, j), b in B.items():
            rows.setdefault(i, []).append((j, b))
        D = {}
        for (i, k), a in A.items():
            for j, b in rows.get(k, ()):
                D[i, j] = D.get((i, j), 0) + a * b
        return {p: d % 5 for p, d in D.items() if d % 5}

    T = add(I, ops[0])
    U = {c: mul(T, add(I, v)) for c, v in zip("abcde", [{}] + ops[1:])}
    for c, A in list(U.items()):
        U[c.upper()] = mul(mul(A, A), mul(A, A))
        assert mul(U[c.upper()], A) == I

    def mat(p):
        z = I
        for c in p:
            z = mul(z, U[c])
        return z

    def rot(w, k):
        lo = "abcde"
        hi = lo[k:] + lo[:k]
        return w.translate(str.maketrans(lo + lo.upper(), hi + hi.upper()))

    def span(B, L=()):
        piv = {}
        Q = deque(B)
        while Q:
            row = Q.popleft()
            while row:
                i = min(row)
                if i not in piv:
                    piv[i] = add({}, row, pow(row[i], -1, 5))
                    Q.extend(mul(row, g) for g in L)
                    break
                row = add(row, piv[i], -row[i])
        return list(piv.values())

    # On V_D, x acts trivially, also in x^{-1} t_4 ... and in theta^5.
    # The images of Y are the first two words, and rho(Y) the next two.
    E = {(0, N - 1): 1}

    mats = [mat(rot(v, k)) for v in S for k in range(5)]
    X = span([E], mats)
    assert len(X) == 50

    for v in extras:
        g = mat(v)
        assert len(span(X + [mul(u, g) for u in X])) == len(X)
    print(
        "Shared orbit span",
        len(X),
        "stable under",
        len(extras),
        "extra shifts and their reflections by symmetry.",
    )


if len(sys.argv) == 1:
    import BridgeDirect

    assert BridgeDirect.S == S
elif len(sys.argv) == 2:
    matrix_check(sys.argv[1])
else:
    raise SystemExit("usage: python3 -B Bridge25.py [BridgeModule.log]")


# Construct a replay in the free group. Every checked transition is justified by
# earlier words with signs, a conjugate fifth power or one of the original generators.
def index_bound(seeds):
    path = [""]
    par = [(0, [])]
    adj = [{}]
    words = [""] + seeds
    counts = Counter()

    def rev(u):
        return [-i for i in reversed(u)]

    def prove(w, u):
        assert all(0 < abs(i) < len(words) for i in u)
        assert free(w) == free("".join(words[i] if i > 0 else inv(words[-i]) for i in u))
        words.append(free(w))
        counts["product"] += 1
        return [len(words) - 1]

    def power(i, w):
        assert w
        words.append(path[i] + w * 5 + inv(path[i]))
        counts["power"] += 1
        return [len(words) - 1]

    def find(i):
        u = []
        while par[i][0] != i:
            u += par[i][1]
            i = par[i][0]
        return i, u

    def merge(i, j, u):
        i, v = find(i)
        j, w = find(j)
        if i == j:
            return False
        u = rev(v) + u + w
        if i < j:
            i, j, u = j, i, rev(u)
        par[i] = (j, prove(path[i] + inv(path[j]), u))
        for c, (k, v) in list(adj[i].items()):
            edge(i, c, k, v)
        adj[i].clear()
        return True

    def edge(i, c, j, u):
        for i, c, j, u in [(i, c, j, u), (j, inv(c), i, rev(u))]:
            i, v = find(i)
            j, w = find(j)
            u = rev(v) + u + w
            if c in adj[i]:
                h, p = adj[i][c]
                merge(h, j, rev(p) + u)
            else:
                adj[i][c] = (j, u)

    def step(i, c):
        if i is None:
            return None, []
        i, u = find(i)
        if c not in adj[i]:
            return None, []
        k, p = adj[i][c]
        k, v = find(k)
        return k, u + p + v

    def loop(i, w, u):
        j = i
        p = []
        for c in w:
            k, q = step(j, c)
            if k is None:
                k = len(par)
                path.append(path[j] + c)
                par.append((k, []))
                adj.append({})
                edge(j, c, k, [])
            j = k
            p += q
        merge(j, i, rev(p) + u)

    for k, s in enumerate(seeds, 1):
        loop(0, s, [k])
    for i in range(len(par)):
        for c in "ab":
            if c in adj[find(i)[0]]:
                loop(i, c * 5, power(i, c))
    roots = [a + b for a in "aAbB" for b in ["", *"aAbB"] if b != inv(a)]
    while True:
        change = False
        for i in range(len(par)):
            if find(i)[0] != i:
                continue
            for v in roots:
                j = i
                w = v * 5
                q = []
                for l, c in enumerate(w):
                    h, p = step(j, c)
                    if h is None:
                        break
                    j = h
                    q += p
                else:
                    if find(j)[0] != find(i)[0]:
                        assert merge(j, i, rev(q) + power(i, v))
                        change = True
                    continue
                k = i
                p = []
                for b in inv(w[l + 1 :]):
                    k, h = step(k, b)
                    if k is None:
                        break
                    p += h
                else:
                    edge(j, c, k, rev(q) + power(i, v) + p)
                    change = True
        if not change:
            break
    V = {i for i in range(len(par)) if find(i)[0] == i}
    assert 0 in V and path[0] == ""
    for i in V:
        for c in "aAbB":
            j, u = step(i, c)
            assert j in V
            prove(path[i] + c + inv(path[j]), u)
    print("Coset representatives", len(V), "verified transitions", 4 * len(V), dict(counts))
    return len(V)


seeds = [reduced(subst(D, v)) for v in extras]
seeds.extend(apply(theta, y, i) for i in range(5) for y in Y)
seeds = seeds + [reduced(rho(v)) for v in seeds] + [J]
assert index_bound(seeds) == 25
