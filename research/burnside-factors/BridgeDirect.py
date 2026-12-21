# codex-2f29, task 385
"""Direct computation for the shared words. No imports from the repository.
The first elimination applies both to the graded module and, after
proving degree four vanishes, to the actual right log operators.
The words are evaluated with right actions. Run with Python 3.9+.
"""
import itertools as it

if not __debug__:
    raise RuntimeError("Assertions required")
from functools import lru_cache as memo


def add(r, v, u=1):
    for i, k in v.items():
        g = (r.get(i, 0) + u * k) % 5
        if g:
            r[i] = g
        else:
            r.pop(i, None)


def reduce(r, piv, insert=False):
    r = dict(r)
    o = {}
    while r:
        j = min(r)
        k = r[j]
        if j not in piv:
            if insert:
                p = {i: (a * pow(k, -1, 5)) % 5 for i, a in r.items()}
                piv[j] = p
                return {}
            o[j] = r.pop(j)
        else:
            add(r, piv[j], -k)
    return o


def canon(w):
    # w list of (a,i), final power. a means T^a h_i T^-a.
    labs = sorted(i for a, i in w[0])
    return ((tuple((a, labs.index(i)) for a, i in w[0]), w[1]), tuple(labs))


def lift(w, lab):
    return (tuple((a, lab[i]) for a, i in w[0]), w[1])


# ((a_1,i_1), ... , (a_n,i_n)),t denotes e times the
# ordered product of T^a Y_i T^-a, followed by T^t.
# Reduce an (n-1)-letter prefix, then append the last letter and
# reduce the final exponent by the ordinary T-norm.
@memo(None)
def expand(w):
    arr, t = w
    if not arr:
        return {w: 1} if t != 4 else {((), i): 4 for i in range(4)}
    p, j = arr[-1]
    u, labels = canon((arr[:-1], p))
    ret = {}
    for b, c in expand(u).items():
        b = lift(b, labels)
        t2 = (b[1] + t - p) % 5
        arr2 = b[0] + ((b[1], j),)
        if t2 == 4:
            for l in range(4):
                add(ret, {(arr2, l): 1}, -c)
        else:
            add(ret, {(arr2, t2): 1}, c)
    return reduce(ret, pivs[len(arr)])


basis = [[((), i) for i in range(4)]]
pivs = [{}]

# Each descriptor stores m,q,p and n pairs of offset/label.
# The first n-m pairs are a prefix, the last m vary in the norm.
rows = [
    """12020""",
    """2124110 2124041 2123041 2214130 2203001 2101041""",
    """113323130 113323031 210304221 310423120 221310042 211311002 321124130 210302142 221301201 112312022 210321110 310124041 210320041 110322130 310200211 311014230 312203142 321122041 112313012 222302231 113311032 222311210 212304241 320014210 313423100 221323041 313222031 323000221 322001211 322013200 311100231 313201201 313302241""",
    """12332312043 41313424110 32133224110 31031031012 32133103122 11333322130 32130030112 32233223031 31332103341 22333104231 42000434112 42203200102 42111102223""",
]
for n in range(1, 5):
    piv = {}
    pivs.append(piv)
    cols = []
    for i in range(n):
        labels = tuple(j for j in range(n) if j != i)
        for b in basis[n - 1]:
            u, p = lift(b, labels)
            for t in range(4):
                cols.append((u + ((p, i),), t))
    if n == 1:
        for w in cols:
            if w[0][0][0] < 2:
                reduce({w: 1}, piv, True)

    goal = len(cols) - (0, 4, 9, 2, 0)[n]
    for seed in rows[n - 1].split():
        m, q, p, *rest = map(int, seed)
        pairs = tuple(zip(rest[::2], rest[1::2]))
        pr = pairs[: n - m]
        a, x = zip(*pairs[n - m :])
        assert sorted(rest[1::2]) == list(range(n)) and len(rest) == 2 * n
        assert 0 < m <= n and all(int(c) < 5 for c in seed)
        # Assign each new label to exactly one copy in the kth power.
        r = {}
        for k in range(1, 5):
            for slots in it.product(range(k), repeat=m):
                u = pr + tuple(
                    ((p + a[i] + q * slots[i]) % 5, x[i])
                    for i in sorted(range(m), key=slots.__getitem__)
                )
                add(r, expand((u, (p + q * k) % 5)))
        for _ in range(4):
            reduce(r, piv, True)
            v = {}
            for (arr, t), c in r.items():
                if t == 3:
                    for ll in range(4):
                        add(v, {(arr, ll): 1}, -c)
                else:
                    add(v, {(arr, t + 1): 1}, c)
            r = v
    print(
        "Degree",
        n,
        "norm sums",
        len(rows[n - 1].split()),
        "columns",
        len(cols),
        "remaining",
        len(cols) - len(piv),
    )
    assert set(piv) <= set(cols) and len(piv) == goal
    basis.append([w for w in cols if w not in piv])
    expand.cache_clear()


# A permutation preserving the assigned labels leaves the substituted
# vector unchanged. This adds rows for repeated labels.
@memo(None)
def repeat(labs):
    p = {}
    for w in basis[len(labs)]:
        for perm in it.permutations(range(len(labs))):
            if tuple(labs[i] for i in perm) == labs:
                a = {w: 1}
                add(a, expand(lift(w, perm)), -1)
                reduce(a, p, True)
    return p


@memo(None)
def multi(arr, t):
    if len(arr) >= 4:
        return {}
    places = sorted(range(len(arr)), key=lambda i: arr[i][1])
    labs = tuple(arr[i][1] for i in places)
    w = (tuple((a, places.index(i)) for i, (a, j) in enumerate(arr)), t)
    return {(labs, b): c for b, c in reduce(expand(w), repeat(labs)).items()}


@memo(None)
def step(w, r, j):
    labs, b = w
    arr, t = lift(b, labs)
    return multi(arr + (((t + r) % 5, j),), t)


def shift(v, r, j):
    u = {}
    for w, c in v.items():
        add(u, step(w, r, j), c)
    return u


# In a zero-sum word, each shift is T exp(Y_j), inverse
# exp(-Y_j) T^-1. 1/2=3 and 1/6=1 in the base field.
def action(row, s):
    t = 0
    row = dict(row)
    for c in s:
        j = ord(c.lower()) - 97
        u = 1 if c.islower() else -1
        if u > 0:
            t += 1
        if j > 0:
            p = row
            for k in (u, 3, u):
                p = shift(p, t % 5, j)
                if not p:
                    break
                add(row, p, k)
        if u < 0:
            t -= 1
    assert t % 5 == 0
    return row


S = ["aaBC", "aedccBCDDE", "edCC", "dccbaBBCDE"]


def rot(s, k):
    return s.translate(str.maketrans("abcdeABCDE", ("abcde" * 2)[k:][:5] + ("ABCDE" * 2)[k:][:5]))


words = [rot(w, i) for w in S for i in range(5)]
X = {}
Q = [multi((), 0)]
while Q:
    w = Q.pop()
    n = len(X)
    reduce(w, X, True)
    if len(X) > n:
        for u in words:
            Q.append(action(w, u))
print("span via words", len(X))
assert len(X) == 50
for w in X.values():
    for u in words:
        assert not reduce(action(w, u), X)
for i in range(3):
    for j in range(1, 5):
        for w in X.values():
            assert not reduce(shift(w, i, j), X)
print("checked all 12 normalizers")
