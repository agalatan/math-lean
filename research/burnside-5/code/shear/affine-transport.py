"""codex-8e3d, #793. Independent small checks for S175, not the HWW inputs."""

from itertools import product


def inverse(word):
    return [-c for c in reversed(word)]


def reduced(word):
    out = []
    for c in word:
        value = 1 if c > 0 else -1
        if out and out[-1][0] == abs(c):
            value += out.pop()[1]
        if value % 5:
            out.append((abs(c), value % 5))
    return out


def midpoint(w):
    return (w + w[::-1]) * 2 + w


def check_bounds():
    a, b = [1], [2]
    x, y = a + b + a, [-2, -2, 1, 1, -2, -2]
    left, right = midpoint(x + inverse(y)), midpoint(inverse(y) + inverse(x))
    h = left + inverse(right)
    r, q = x + inverse(y * 2) + x, inverse(y) + inverse(x * 2) + inverse(y)
    for u, w in [(left, r), (right, q)]:
        assert reduced(u + u[::-1]) == reduced(w * 5)
    size = len(reduced(h))
    root = max(len(reduced(w)) for w in (r, q))
    assert (size, root) == (52, 11)
    diameter = 658  # Diameter §§1-2, also the input of 31 roots of length <= 6.
    step = 2 * diameter + 1
    test = step + 2 * size
    assert (step, test) == (1317, 1421)
    basis = root + 2 * size
    ordered = root + 4 * size
    assert (basis, ordered) == (115, 219)
    assert (basis + 2 * step, ordered + 2 * step) == (2749, 2853)
    local = basis + 4 * test
    assert local == 5799
    short_loop = 2 * diameter + 5 * 6
    assert 2 * diameter + 6 <= test
    assert basis + 2 * (diameter + short_loop) == 4123 <= local
    print("ambient", basis + 2 * step, ordered + 2 * step, "local", local)


# Columns are four-bit vectors in the basis 1, z, z^2, z^3.
def apply(m, v):
    result = 0
    for i, col in enumerate(m):
        if (v >> i) & 1:
            result ^= col
    return result


def multiply(m, p):
    return tuple(apply(m, col) for col in p)


def check_matrices():
    identity = (1, 2, 4, 8)
    shift = (2, 4, 8, 15)
    powers = [identity]
    for _ in range(4):
        powers.append(multiply(shift, powers[-1]))
    assert multiply(shift, powers[-1]) == identity
    basis = tuple(powers[i][0] for i in [0, -1, 1, -2])
    assert len({apply(basis, x) for x in range(16)}) == 16

    fifth = set()
    for m in product(range(16), repeat=4):
        m2 = multiply(m, m)
        if multiply(multiply(m2, m2), m) == identity:
            fifth.add(m)
            assert m == identity or sum((x >> i) & 1 for i, x in enumerate(m)) % 2
    # j=0 requires m in fifth before the other four tests.
    survivors = {m for m in fifth if all(multiply(m, p) in fifth for p in powers)}
    assert survivors == set(powers) and len(powers) == len(survivors) == 5
    print("matrices", 16**4, "fifth power one", len(fifth), "survivors", len(survivors))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check_bounds()
    check_matrices()
