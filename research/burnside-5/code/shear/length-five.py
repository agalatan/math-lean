"""codex-8e3d · #764. Length-five occurrences in the two signed comparisons.

Run from repository root with python3 -B. Needs Node 20+, no external packages.
"""

from collections import Counter
from functools import lru_cache
from itertools import product
import runpy

if not __debug__:
    raise RuntimeError("Enable assertions")
lib = runpy.run_path("research/burnside-5/code/shear/pentagon-light.py")
get_jet, extend, reduce_row, mod5 = (
    lib[k] for k in ("get_jet", "extend", "reduce_row", "mod5")
)
J2, Y1, Y2, ex = (lib[k] for k in ("J2", "Y1", "Y2", "ex"))
FIRST, FIVE, WORDS, T, K = (lib[k] for k in ("FIRST", "FIVE", "WORDS", "T", "K"))
rows, weight, sub = (lib[k] for k in ("rows", "weight", "sub"))
from Width import check as check_width

check_width()

# Kill every possible conjugate of a short root law, then retain
# individual signed length-five occurrences including repeated types.
jet = get_jet()
base = {}
for w in FIRST:
    for v in jet[w]:
        extend(base, v)
assert len(base) == 44
trgs = [mod5(jet[J2][0] + sgn * jet[Y][0]) for sgn, Y in ((4, Y1), (1, Y2))]

jet = {w: [reduce_row(base, x) for x in arr] for w, arr in jet.items()}
trgs = [reduce_row(base, j) for j in trgs]
j, y, z, *data = rows([J2, Y1 * 5, Y2 * 5] + [w * 5 for w in WORDS])
matrix = dict(zip(WORDS, map(tuple, data)))


def residues(target):
    # Only the last ten central columns are needed after length-four laws.
    basis = [
        next(w for w in FIVE if matrix[w][13:] == tuple(int(i == k) for i in range(10)))
        for k in range(10)
    ]
    free = sorted(set(FIVE) - set(basis))
    assert len(free) == 6
    for vals in product(K, repeat=6):
        c = dict(zip(free, vals))
        rem = target
        for w in free:
            rem = sub(rem, matrix[w], c[w])
        c.update(zip(basis, rem[13:]))
        assert len({c[w] for w in T}) == 1
        yield c


def configs(c, cap):
    def walk(i, trem, rem, ops):
        if i == len(FIVE):
            if trem >= 4:
                yield ops
            return
        w = FIVE[i]
        tail = sum(weight(c[v]) for v in FIVE[i + 1 :])
        for n in range(weight(c[w]), rem + 1 - tail):
            for s in range(-n, n + 1, 2):
                if (s - c[w]) % 5:
                    continue
                pos = (n + s) // 2
                yield from walk(
                    i + 1,
                    trem + n * (w in T),
                    rem - n,
                    ops + [(w, 1)] * pos + [(w, -1)] * (n - pos),
                )

    yield from walk(0, 0, cap, [])


def exact(terms, delta):
    # Record all transverse shifts h. Leave the commutator coordinates z free.
    pivots, choices = {}, []
    for w, k in terms:
        _, x, y, xx, yx, xy, yy = jet[w]
        assert any(n % 5 for n in ex(w))
        extend(pivots, mod5(yx + 4 * xy))
        lin, quad = (x, xx) if ex(w)[1] % 5 else (y, yy)
        choices.append(
            [mod5((k * h % 5) * lin + (k * h * (h - 1) // 2 % 5) * quad) for h in K]
        )
    stack = []
    for opts in choices:
        stack.append((opts, pivots.copy()))
        for v in opts[1:3]:
            extend(pivots, v)

    def visit(i, d):
        if i < 0:
            yield []
            return
        opts, before = stack[i]
        for h, v in enumerate(opts):
            r = mod5(d + 4 * v)
            if reduce_row(before, r):
                continue
            for t in visit(i - 1, r):
                yield t + [h]
        return None

    if reduce_row(pivots, delta):
        return None
    return visit(len(stack) - 1, delta)


hits = set()
deltas = {}
inert = ("AABAB", "AAbAb", "ABABB", "AbAbb")
targets = (sub(j, y), sub(j, z, -1))
for k, tar in enumerate(targets):
    cap = 11 + k
    cnt = Counter()
    for c in residues(tar):
        d = sum(weight(c[w]) for w in FIVE) + 4 * (c[T[0]] == 0)
        if d > cap:
            continue
        delta = trgs[k]
        for w in FIVE:
            delta = mod5(delta + ((-c[w]) % 5) * jet[w][0])
        for recipe in configs(c, cap):
            sol = list(exact(recipe, delta) or [])
            cnt[len(sol)] += 1
            for S in sol:
                pi = tuple(
                    sorted(
                        (w, p, h)
                        for (w, p), h in zip(recipe, S)
                        if any(i % 5 == 0 for i in ex(w))
                    )
                )
                hits.add(pi)
                assert all(
                    w in inert or any(i % 5 == 0 for i in ex(w)) for w, p in recipe
                )
                # Keep residual jet equations for the visible nine terms.
                # The z coordinates of the two inert terms can vary freely.
                assert len(pi) == 9 and len(recipe) == 11
                b = {}
                d = delta
                for (w, p), h in zip(recipe, S):
                    _, x, y, xx, yx, xy, yy = jet[w]
                    if all(i % 5 for i in ex(w)):
                        extend(b, mod5(yx + 4 * xy))
                    lin, quad = (x, xx) if ex(w)[1] % 5 else (y, yy)
                    d = mod5(
                        d + ((-p * h) % 5) * lin + ((-p * h * (h - 1) // 2) % 5) * quad
                    )
                deltas.setdefault(pi, set()).add((tuple(b.items()), d))
    print(
        ("Y1", "Y2")[k],
        "recipes by number of transverse assignments",
        sorted(cnt.items()),
    )
    assert cnt == [Counter({0: 112, 200: 8}), Counter({0: 528})][k]


P, Z = 100151, 47062
assert all(P % i for i in range(2, 318))
assert Z != 1 and pow(Z, 5, P) == 1
# b shift, b phase polynomial, translation vector. Rows 2 and 3 use common phases on gamma_3.
models = [
    (0, lambda i: i, (0, 0, 1, -(Z**3), 0)),
    (0, lambda i: (i + 1) ** 3, (0, 1, -(Z**2), 0, 0)),
    (2, lambda i: i**3, (0, 0, 19668, 1, 0)),
    (2, lambda i: i**3 + 2 * i, (0, 0, 7521, 1, 0)),
]


@lru_cache(None)
def val(m, w):
    s, f, v = models[m]
    out = []
    for j in K:
        i, k, t = j, 0, 0
        for c in w:
            if c == "a":
                i = (i - 1) % 5
            elif c == "A":
                i = (i + 1) % 5
            elif c == "b":
                t = (t + Z**k * v[i]) % P
                k = (k + f(i)) % 5
                i = (i + s) % 5
            else:
                assert c == "B"
                i = (i - s) % 5
                k = (k - f(i)) % 5
                t = (t - Z**k * v[i]) % P
        assert i == j and not k
        out.append(t)
    return tuple(out)


for m in range(4):
    for l in range(1, 5):
        for t in product("aAbB", repeat=l):
            assert not any(val(m, "".join(t) * 5))
    for w in inert:
        assert not any(val(m, w * 5))
assert not any(val(1, Y1 * 5))


def inv(w):
    return w[::-1].swapcase()


@lru_cache(None)
def term(m, t, z):
    w, p, h = t
    assert (w in T) == (ex(w)[1] % 5 == 0)
    g = ("b" if w in T else "a") * h + "BAba" * z
    u = w if p > 0 else inv(w)
    return val(m, g + u * 5 + inv(g))


def add(x, y, sign=1):
    return tuple((a + sign * b) % P for a, b in zip(x, y))


def heavy(m):
    return val(m, "ABA" + Y1 * 5 + "aba")


def combos(choices):
    for v in product(K, repeat=len(choices)):
        yield v, tuple(sum(col) % P for col in zip(*(q[b] for q, b in zip(choices, v))))


def heis(t):
    assert [w in T for w, p, h in t] == [True] * 4 + [False] * 5
    vs = [[term(0, q, z) for z in K] for q in t]
    d = {}
    for v, x in combos(vs[:4]):
        d.setdefault(x, []).append(v)
    X = add(val(0, J2), heavy(0), -1)
    for v, y in combos(vs[4:]):
        for u in d.get(add(X, y, -1), []):
            yield u + v


def jetok(t, zs):
    for bd, d in deltas[t]:
        for z, (w, p, h) in zip(zs, t):
            d = mod5(d + ((-p * z) % 5) * mod5(jet[w][4] + 4 * jet[w][5]))
        if not reduce_row(dict(bd), d):
            return True
    return False


def opts(row):
    return [
        tuple((a * Z ** ((i * x + y) % 5)) % P for i, a in enumerate(row))
        for x, y in product(K, repeat=2)
    ]


def cut(t, zs):
    # First four terms keep linear phases. Relax the other phases independently by site.
    A = [term(1, q, z) for q, z in zip(t, zs)]
    goals = []
    for i, r in enumerate(val(1, J2)):
        d = {r}
        for v in A[4:]:
            d = {(a - v[i] * Z**k) % P for a in d for k in K}
        goals.append(d)
    j = min(K, key=lambda i: len(goals[i]))
    vs = list(map(opts, A[:4]))
    d = {}
    for x, y in product(*vs[:2]):
        q = add(x, y)
        d.setdefault(q[j], []).append(q)
    for x, y in product(*vs[2:]):
        q = add(x, y)
        for a in goals[j]:
            for w in d.get((a - q[j]) % P, []):
                if all(v in g for v, g in zip(add(q, w), goals)):
                    return True
    return False


def dual(t, zs):
    # Match the eight terms visible in model 2. Carry the SAME phase
    # choices over to model 3, then test the other two terms.
    def get(m):
        return list(map(opts, [term(m, q, z) for q, z in zip(t, zs)] + [heavy(m)]))

    A, B = get(2), get(3)
    I = [i for i in range(10) if any(A[i][0])]
    L = [i for i in range(10) if i not in I]
    assert len(I) == 8
    extra = {add(x, y) for x, y in product(*(B[i] for i in L))}

    def tuples(U, goal, sign):
        o = [A[i] for i in U]
        for a, b, c, d in product(range(25), repeat=4):
            yield tuple(
                (i + sign * (j + k + l + m)) % P
                for i, j, k, l, m in zip(goal, o[0][a], o[1][b], o[2][c], o[3][d])
            ), (a, b, c, d)

    lhs = {}
    for x, q in tuples(I[:4], val(2, J2), -1):
        if x not in lhs:
            lhs[x] = q
        elif type(lhs[x]) == tuple:
            lhs[x] = [lhs[x], q]
        else:
            lhs[x].append(q)
    for x, q in tuples(I[4:], (0,) * 5, 1):
        if x not in lhs:
            continue
        prv = lhs[x]
        for p in ([prv] if type(prv) == tuple else prv):
            r = tuple(
                (a - sum(c)) % P
                for a, c in zip(val(3, J2), zip(*(B[i][b] for i, b in zip(I, p + q))))
            )
            if r in extra:
                return True
    return False


surv = {(t, z) for t in hits for z in heis(t) if jetok(t, z)}
assert len(hits) == 30 and len(surv) == 16
print(
    "Projected shifts, then shifts with Heisenberg and jet commutators",
    len(hits),
    len(surv),
)
surv2 = {(t, z) for t, z in surv if cut(t, z)}
assert len(surv2) == 4
print("Paired positions after the Cut action", len(surv2))
tested = 0
for t, z in sorted(surv2):
    if z[4] > z[5]:
        assert t[4] == t[5] and (t, z[:4] + (z[5], z[4]) + z[6:]) in surv2
        continue
    print("Testing paired phases at", t, z)
    tested += 1
    assert not dual(t, z)
assert tested == 2
print("Length-five occurrences required: Y1 >= 12, Y2 >= 13")


def perimeter():
    # The first signed type. Reuse S167's support relaxations with the
    # full, unprojected module. The records above use a different quotient.
    profiles, supports, possible = (
        lib[k] for k in ("profiles", "supports", "possible")
    )
    cap = 101
    full = get_jet()
    count = passed = 0
    for low, c in profiles(matrix, targets[0], 1, cap):
        extra = 4 * (c[T[0]] == 0)
        base = sum(len(w) * weight(c[w]) for w in WORDS) + 5 * extra
        fives = sum(weight(c[w]) for w in FIVE) + extra
        if base + 5 * max(0, 12 - fives) > cap:
            continue
        d = mod5(full[J2][0] + 4 * full[Y1][0])
        for w, k in c.items():
            d = mod5(d + (-k % 5) * full[w][0])
        for terms in supports(c, cap - low):
            count += 1
            if not possible(full, terms, d):
                continue
            passed += 1
            assert base == 89 and fives == 11
            assert not c["ABAb"] and "ABAb" in terms
            del terms["ABAb"]
            assert not possible(full, terms, d)
            assert base + 5 + 2 * len("ABAb") > cap
    print("Light budget", cap, "supports", count, "passing before deletion", passed)
    assert count == 2380 and passed == 4
    print("First signed type requires total perimeter at least", 5 * (13 + cap + 2))


perimeter()
