"""One-heavy free certificate lower bounds in the S167/S169 setting."""

from collections import defaultdict, Counter
from itertools import product
from functools import lru_cache
import runpy, os, sys, re

if not __debug__:
    raise RuntimeError("Enable assertions")
os.chdir(sys.argv[1])
lib = runpy.run_path("research/burnside-5/code/shear/pentagon-light.py")
(
    J2,
    Y1,
    Y2,
    WORDS,
    FIRST,
    FIVE,
    T,
    ex,
    sub,
    rows,
    profiles,
    get_jet,
    extend,
    reduce_row,
    possible,
    mod5,
) = (
    lib[k]
    for k in "J2 Y1 Y2 WORDS FIRST FIVE T ex sub rows profiles get_jet extend reduce_row possible mod5".split()
)


def variants(n):
    for s in product("aAbB", repeat=n):
        if any(s[i] == s[i - 1].swapcase() for i in range(n)):
            continue
        w = "".join(s)
        if w == min(v[i:] + v[:i] for v in (w, w[::-1].swapcase()) for i in range(n)):
            yield w


allroots = [w for n in range(1, 6) for w in variants(n)]


def primitive(w):
    return not any(w == w[:i] * (len(w) // i) for i in range(1, len(w)))


print(
    "all / primitive counts",
    Counter(map(len, allroots)),
    Counter(len(w) for w in allroots if primitive(w)),
)
j, y, z, *data = rows([J2, Y1 * 5, Y2 * 5] + [w * 5 for w in WORDS + allroots])
matrix = dict(zip(WORDS + allroots, data))


def norm(w):
    # Signed placements of w^5 in a canonical type in D, pure powers separately
    if len(set(w)) == 1:
        return w[0], len(w)
    for i in range(len(w)):
        w = w[1:] + w[:1]
        if w[0].lower() != w[-1].lower():
            break
    w = re.sub(r"(.)\1{2,}", lambda m: m[1].swapcase() * (5 - len(m[0])), w)
    for k in (1, 2):
        for v in WORDS[2:]:
            if len(v) * k != len(w):
                continue
            if w in v * (2 * k):
                return v, k
            if w[::-1].swapcase() in v * (2 * k):
                return v, -k
    raise AssertionError(w)


opts = defaultdict(set)
for u in allroots:
    w, k = norm(u)
    assert matrix[u] == tuple(k * i % 5 for i in matrix[w])
    for s in (1, -1):
        opts[w].add((s * k, *(s * i for i in ex(u)), primitive(u)))

jet = get_jet()
from Width import check as check_width

check_width()


def setup(prim):
    for w in WORDS:
        assert any(not prim or p for _, _, _, p in opts[w])
    return {w: [(k, a, b) for k, a, b, p in opts[w] if not prim or p] for w in WORDS}


def low(c, min5):
    return sum(minimum[w, c[w]] for w in FIRST) + max(
        min5, sum(minimum[w, c[w]] for w in FIVE) + 4 * (c[T[0]] == 0)
    )


def reachable(c, delta, min5, minl, cap):
    # Every active type with a given signed residue needs one or more moves.
    # A singleton (one raw root) can only use one of the five transverse shifts.
    def admissible(terms):
        return sum(cost(w, c[w], w in terms, terms.get(w) == 0) for w in FIRST) + max(
            min5,
            sum(cost(w, c[w], w in terms, terms.get(w) == 0) for w in FIVE)
            + 2 * max(0, 2 - sum(w in terms for w in T)),
        )

    def search(terms, opts):
        n = admissible(terms)
        if n > cap:
            return False
        # Maximal perimeter at this move count, even allowing spare roots of length 5
        if (
            sum(
                (5 - maxlen[w]) * cost(w, c[w], w in terms, terms.get(w) == 0)
                for w in FIRST
            )
            > cap * 5 - minl
        ):
            return False
        piv = {}
        for w in terms:
            for v in jet[w][1:]:
                extend(piv, v)
        v = reduce_row(piv, delta)
        if v:
            ix = ((v & -v).bit_length() - 1) // 8 * 8
            required = [
                w
                for w in opts
                if w not in terms
                and any((reduce_row(piv, u) >> ix) & 255 for u in jet[w][1:])
            ]
        elif possible(jet, terms, delta):
            return True
        else:
            required = opts.copy()
        for w in required:
            opts.remove(w)
            if search(terms | {w: 0}, opts.copy()):
                return True
        return False

    terms = {w: (c[w] if minimum[w, c[w]] == 1 else 0) for w in WORDS[2:] if c[w]}
    opts = [w for w in WORDS[2:] if w not in terms or terms[w]]
    return search(terms, opts)


@lru_cache(None)
def cost(w, c, on, many):
    if len(w) == 1:
        return minimum[w, c]
    if not on:
        return 0
    if not many:
        return 1
    return next(n for n in range(2, 6) if any(s == c for s, a, b in raw(w, n)))


@lru_cache(None)
def raw(w, n):
    if n == 0:
        return {(0, 0, 0)}
    return {
        ((s + k) % 5, a + u, b + v)
        for s, a, b in raw(w, n - 1)
        for k, u, v in choices[w]
    }


data0 = [
    (eps, Y, target, min5, list(profiles(matrix, target, eps, 999)))
    for eps, Y, target, min5 in [(1, Y1, sub(j, y), 12), (-1, Y2, sub(j, z, -1), 13)]
]
for prim in (True, False):
    cost.cache_clear()
    raw.cache_clear()
    maxlen = {
        w: max(
            len(u) for u in allroots if norm(u)[0] == w and (not prim or primitive(u))
        )
        for w in WORDS
    }
    choices = setup(prim)
    minimum = {}
    for w, L in choices.items():
        minimum[w, 0] = 0
        for n in (1, 2):
            for coeff in product([t[0] for t in L], repeat=n):
                minimum.setdefault((w, sum(coeff) % 5), n)
    for eps, Y, target, min5, allc in data0:
        feasible = sorted([(low(c, min5), c) for _, c in allc], key=lambda t: t[0])
        minl = 103 if eps == 1 else 111
        cap, expected = {
            (True, 1): (25, 100),
            (True, -1): (26, 94),
            (False, 1): (24, 120),
            (False, -1): (25, 85),
        }[prim, eps]
        tests = 0
        assert len(feasible) == 5**6
        for n, c in feasible:
            if n > cap:
                break
            tests += 1
            delta = mod5(jet[J2][0] + (-eps % 5) * jet[Y][0])
            for w in WORDS:
                delta = mod5(delta + (-c[w] % 5) * jet[w][0])
            assert not reachable(c, delta, min5, minl, cap)
        assert tests == expected
        print(
            "primitive only",
            prim,
            Y,
            "cap",
            cap,
            "excluded profiles",
            tests,
            "required moves >=",
            cap + 1,
        )
