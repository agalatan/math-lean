# codex-8e3d, #175. Rule out all lists of at most eight roots in class seven.
from itertools import product
from functools import lru_cache
from example import magnus, lines, word, solve
from table import comm

C = "ABab"
U = comm("a", C)
V = comm(C, "b")


@lru_cache(None)
def sig(i, s, k, u=0, v=0):
    w = lines[i] * s + C * k + U * u + V * v
    return [x % 5 for x in magnus(w * 5, 7)[32:]]


def sub(x, y, c=1):
    return [(a - c * b) % 5 for a, b in zip(x, y)]


def contains(cols, goal):
    basis = {}
    for col in cols + [goal]:
        for i, b in basis.items():
            if col[i]:
                col = sub(col, b, col[i])
        if not any(col):
            continue
        i = next(i for i, t in enumerate(col) if t)
        basis[i] = [(a * pow(col[i], -1, 5)) % 5 for a in col]
    return not any(col)


A = [sig(i, 1, 0) for i in range(6)]
B = [sub(sig(i, 1, 1), A[i]) for i in range(6)]
target = [v % 5 for v in magnus(word, 7)[32:]]
assert not any(magnus(word, 7)[2:32])
(S,) = solve([v[:32] for v in A], target[:32])
assert S == (0, 4, 4, 0, 2, 0)
rhs = target
for s, a in zip(S, A):
    rhs = sub(rhs, a, s)
K = list(solve([v[:96] for v in B], rhs[:96]))
assert K == [tuple((x + t) % 5 for x in (0, 3, 4, 1, 2, 0)) for t in range(5)]


def possible(ks, counts):
    goal = target[96:]
    cols = []
    for i, (s, k, n) in enumerate(zip(S, ks, counts)):
        if n == 0:
            assert s == k == 0
            continue
        # The weight-three perturbations always enter with multiplier s^4=1.
        for u, v in [(1, 0), (0, 1)]:
            cols.append(sub(sig(i, 1, 0, u, v), A[i])[96:])
        if n == 2 and s == k == 0:
            # Up to degree three the second root is the inverse of the
            # first, with possible U,V corrections already included.
            continue
        if n == 1:
            assert s
            goal = sub(goal, sig(i, s, k)[96:])
        else:
            goal = sub(sub(goal, A[i][96:], s), B[i][96:], k)
            # Relax all further constraints on this line. Any sum with
            # totals s,k is covered, even with arbitrarily many summands.
            for j in range(1, 5):
                for h in range(5):
                    vec = sub(sub(sig(i, j, h), A[i], j), B[i], h)
                    assert not any(vec[:96])
                    cols.append(vec[96:])
    return contains(cols, goal)


tested = 0
for ks in K:
    # Necessary degree-two condition from the integral expansion.
    z = int((sum(ks) + 3 * sum(i * S[i] for i in range(5))) % 5 != 0)
    opts = [(1, 2) if s else (2,) if k else (0, 2, 3) for s, k in zip(S, ks)]
    cases = 0
    for counts in product(*opts):  # cap at 2 if totals nonzero, at 3 otherwise
        if z + sum(counts) > 8:
            continue
        cases += 1
        assert not possible(ks, counts), (ks, counts)
    tested += cases
    print(ks, "needs at least", z, "zero-direction roots, cases excluded", cases)
print(
    "All", tested, "candidate profiles excluded. At least nine factors in class seven."
)
