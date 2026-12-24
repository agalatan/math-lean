"""Exact controls and the 256 decagon subsets for DECAGONMATRICES.md.

codex-8e3d, task #873. No external dependencies.
"""

from itertools import combinations, product

J2 = "aabABABaBBabAbABababABBABaBabAABabbabAbbAB"
I = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
CLASSES = tuple(product(range(1, 5), (1, 2)))
SUFFICIENT = ((1, 1), (4, 1), (2, 1), (1, 2), (2, 2))


def check(ok, label):
    if not ok:
        raise ValueError(label)


def gf16(a, b):
    # Polynomial bits with modulus X^4 + X + 1.
    z = 0
    while b:
        if b & 1:
            z ^= a
        a <<= 1
        if a & 16:
            a ^= 0b10011
        b >>= 1
    return z


def mul(a, b, field):
    def dot(row, col):
        if field == 11:
            return sum(x * y for x, y in zip(row, col)) % 11
        check(field == 16, "field")
        x, y, z = (gf16(x, y) for x, y in zip(row, col))
        return x ^ y ^ z

    return tuple(tuple(dot(row, col) for col in zip(*b)) for row in a)


def power(g, n, field):
    h = I
    for _ in range(n):
        h = mul(h, g, field)
    return h


def evaluate(letters, w, field):
    g = I
    for s in w:
        g = mul(g, letters[s], field)
    return g


def area():
    x = y = z = 0
    for s in J2:
        u, v = {"a": (1, 0), "A": (-1, 0), "b": (0, 1), "B": (0, -1)}[s]
        x, y, z = x + u, y + v, z + x * v
    check((len(J2), x, y, z) == (42, 0, 0, 10), "signed area")
    print("J2 length, exponent sums, signed area", len(J2), x, y, z)


def control():
    # BF37, reduced under the cyclotomic specialization zeta -> 3.
    z = 3
    check(pow(z, 5, 11) == 1 and z != 1, "primitive fifth root")
    t = (z + pow(z, -1, 11)) % 11
    a = ((1, 0, 0), (0, z, 0), (0, 0, pow(z, 3, 11)))
    b = ((0, 1, 0), (t, 0, 1), (t, 0, -t % 11))
    letters = {"a": a, "A": power(a, 4, 11), "b": b, "B": power(b, 4, 11)}
    count = 0
    for n in range(1, 4):
        for w in product(letters, repeat=n):
            if any(s.swapcase() == u for s, u in zip(w, w[1:])):
                continue
            check(power(evaluate(letters, w, 11), 5, 11) == I, w)
            count += 1
    check(count == 52, "reduced words through three letters")
    print("G3 fifth powers checked", count)
    for w in ("aabb", "aaBB"):
        check(power(evaluate(letters, w, 11), 5, 11) != I, w)
    print("failing roots aabb aaBB")
    value = evaluate(letters, J2, 11)
    check(value == ((3, 2, 3), (4, 0, 5), (3, 4, 9)), "BF37 separation")
    print("BF37 J2 mod 11", value)
    return a, b


def separating_masks(field, a, b):
    # Re-evaluate the *literal* J2 on every marking, not its orbit.
    for x, y in ((a, b), (b, a)):
        for r, s in product(range(1, 5), repeat=2):
            u = [power(x, r * i, field) for i in range(6)]
            v = [power(y, s * j, field) for j in range(6)]
            check(u[5] == I and v[5] == I, "pure roots")
            letters = {"a": u[1], "A": u[4], "b": v[1], "B": v[4]}
            if evaluate(letters, J2, field) != I:
                yield frozenset((i, j) for i, j in CLASSES
                                if power(mul(u[i], v[j], field), 5, field) == I)


def canonical(i, j):
    i, j = i % 5, j % 5
    return (i, j) if j in (1, 2) else (5 - i, 5 - j)


def classify():
    a, b = control()
    witnesses = set(separating_masks(11, a, b))
    witnesses.update(separating_masks(11, a, ((1, 1, 0), (0, 4, 1), (0, 0, 9))))
    check(all(any(gf16(x, y) == 1 for y in range(1, 16)) for x in range(1, 16)),
          "inverses in F16")
    x = ((1, 0, 0), (0, 8, 0), (0, 0, 15))
    y = ((0, 1, 1), (12, 12, 14), (10, 3, 10))
    letters = {"a": x, "A": power(x, 4, 16), "b": y, "B": power(y, 4, 16)}
    check(evaluate(letters, J2, 16) != I, "F16 separation")
    for w in ("ab", "Ab", "aab", "abb", "AAbb"):
        check(power(evaluate(letters, w, 16), 5, 16) == I, w)
    witnesses.update(separating_masks(16, x, y))
    forced = set()
    for r, s in product(range(1, 5), repeat=2):
        forced.add(frozenset(canonical(i * r, j * s) for i, j in SUFFICIENT))
        forced.add(frozenset(canonical(j * s, i * r) for i, j in SUFFICIENT))

    counts = []
    for n in range(9):
        yes = no = 0
        for subset in combinations(CLASSES, n):
            mask = frozenset(subset)
            vanishes = any(f <= mask for f in forced)
            survives = any(mask <= w for w in witnesses)
            check(vanishes != survives, ("missing or conflicting verdict", subset))
            yes += vanishes
            no += survives
        counts.append((yes, no))
    print("size 0 to 8, (forced, separating)", counts)
    check(counts == [(0, 1), (0, 8), (0, 28), (0, 56), (0, 70),
                     (8, 48), (20, 8), (8, 0), (1, 0)], "classification")


if __name__ == "__main__":
    area()
    classify()
