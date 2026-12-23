"""codex-8e3d, #748. The abelian linear components of the 33-root example."""
from itertools import permutations
from math import prod
from pathlib import Path

source = Path(__file__).resolve().parents[3] / "burnside-star/moments/ShortBasis.mjs"
roots = source.read_text().split("const roots = `")[1].split("`")[0].split()


def rotate(v, by):
    # Coefficients on 1, z, z^2, z^3, z^4 before reducing by Phi_5.
    return [v[(i-by) % 5] for i in range(5)]


def reduce(v):
    return tuple(x-v[4] for x in v[:4])


def norm(v):
    cols = [reduce(rotate(v, i)) for i in range(4)]
    total = 0
    for p in permutations(range(4)):
        inversions = sum(x > y for i, x in enumerate(p) for y in p[i+1:])
        total += (-1)**inversions * prod(row[i] for row, i in zip(cols, p))
    return total


def affine(w, t):
    # Act on the right, a(x) = z*x and b(x) = z^t*x+1.
    v, k = [0]*5, 0
    for c in w:
        r = {'a': 1, 'A': -1, 'b': t, 'B': -t}[c]
        if c == 'B':
            v[0] -= 1
        v = rotate(v, r)
        if c == 'b':
            v[0] += 1
        k += r
    return k % 5, v


def check():
    assert len(roots) == 33 and roots[:2] == ['A', 'B']
    for t in range(1, 5):
        cases = {}
        for j, w in enumerate(roots, 1):
            k, v = affine(w, t)
            if not k:
                cases[j] = v
        if t == 1:
            assert list(cases) == [14, 28]
            for j, v in cases.items():
                print(t, j, roots[j-1], reduce(v), norm(v))
                assert norm(v) == 11
                assert sum(x*9**i for i, x in enumerate(v)) % 11 == 0
        else:
            j = {2: 7, 3: 5, 4: 18}[t]
            v = cases[j]
            print(t, j, roots[j-1], reduce(v), norm(v))
            assert norm(v) == 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check()
