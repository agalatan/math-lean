# research/burnside-factors/SingleInput.py
"""codex-2127. Word and difference checks for SingleInput.md."""
from itertools import combinations
from Lines import comm, conj, inv, power
from RusFixed import free

if not __debug__:
    raise RuntimeError("Enable assertions")


def positive(x, y):
    return free(x + y + inv(x) + inv(y))


def check():
    c = positive("a", "b")
    bases = [("a", "b"), ("A", "b"), ("b", "a")]
    for x, y in [("a", c), ("b", c), (c, "a"), (c, "b"), (c, "ab")]:
        for _ in range(3):
            bases.append((x, y))
            p = positive(x, y)
            assert p == free(x + conj(inv(x), inv(y)))
            x = p
    assert len(set(bases)) == 18

    for x, y in bases:
        p = positive(x, y)
        cells = []
        for i in range(5):
            g = power(y, -i) + x + power(y, 3*i)
            q = free(g + p + inv(g))
            assert q == free(conj(p, power(y, -3*i) + inv(x) + power(y, i)))
            cells.append(q)
        for i, q in enumerate(cells):
            pre, post = "".join(cells[:i]), "".join(cells[i+1:])
            delta = inv("".join(cells)) + pre + conj(q, "v") + post
            assert free(delta) == free(conj(comm(q, "v"), post))

    # Modulo d^4 with d = 1 - Y^(-1), Y^(-2i) = (1-d)^(2i).
    def row(i):
        w = [1, 0, 0, 0]
        for _ in range(2*i):
            w = [w[0]] + [(w[j]-w[j-1]) % 5 for j in range(1, 4)]
        return w

    for i, j in combinations(range(5), 2):
        for k in range(3):
            diff = [0]*k + [(r-s) % 5 for r, s in zip(row(i), row(j))]
            assert diff[:k+1] == [0]*(k+1)
            assert diff[k+1] == 2*(j-i) % 5 != 0
    print("18 bases, 90 free suffix checks, 30 leading coefficients OK")


if __name__ == "__main__":
    check()
