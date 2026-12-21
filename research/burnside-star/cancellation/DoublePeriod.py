"""codex-8e3d, #296. Finite checks for DoublePeriod.md, outside Lean."""
from itertools import product


def inv(word):
    return tuple((c, 5 - e) for c, e in reversed(word))


def reduce_word(word):
    out = []
    for c, e in word:
        if out and out[-1][0] == c:
            e = (e + out.pop()[1]) % 5
        if e:
            out.append((c, e))
    return tuple(out)


def canonical(w):
    return min(u[i:] + u[:i] for u in (w, inv(w)) for i in range(len(u)))


def exceptional(m):
    partners = {}
    for color in range(2):
        for labels in product(range(1, 5), repeat=m // 2 + 1):
            segment = tuple(((color + j) % 2, t) for j, t in enumerate(labels))
            x, A, y = segment[:1], segment[1:-1], segment[-1:]
            B = A + y + inv(A)
            w = reduce_word((B + x) * 2 + x)
            other = reduce_word((inv(A) + inv(x) + A + inv(y)) * 2 + inv(y))
            h = inv(x) + A + inv(y)
            assert reduce_word(inv(B + x) * 5 + w) == reduce_word(h + other + inv(h))
            # The doubled turn is at the last position in this spelling.
            for u in (w, other):
                assert len(u) == 2 * m
                assert all(u[i][0] != u[i - 1][0] for i in range(2 * m))
                assert [i for i in range(m) if u[i] != u[i + m]] == [m - 1]
                assert u[-1][1] == (2 * u[m - 1][1]) % 5
            a, b = canonical(w), canonical(other)
            assert a != b and partners.setdefault(a, b) == b
    assert len(partners) == 4 ** (m // 2 + 1)
    assert all(partners[b] == a for a, b in partners.items())
    return partners


def census(m):
    types = set()
    for labels in product(range(1, 5), repeat=2 * m):
        w = tuple((j % 2, t) for j, t in enumerate(labels))
        if all(w != w[i:] + w[:i] for i in range(2, 2 * m, 2)):
            types.add(canonical(w))
    # Independently identify possible exceptional rings using the arm equations.
    rings = set()
    for w in types:
        for i in range(2 * m):
            z = [v for _, v in w[i:] + w[:i]]
            if z[0] != 2 * z[m] % 5 or z[1:m] != z[m + 1:]:
                continue
            if all(z[j] + z[m - j] == 5 for j in range(1, m // 2)):
                rings.add(w)
    return types, rings


if __name__ == '__main__':
    for m in (2, 4, 6, 8, 10):
        pairs = exceptional(m)
        if m <= 4:
            types, rings = census(m)
            assert rings == set(pairs)
            assert len(types) == (16 ** m - 16 ** (m // 2)) // (2 * m)
            remaining = len(types) - len(pairs) // 2
            print(m, len(types), 'types,', len(pairs) // 2, 'pairs,', remaining, 'retained')
            if m == 2:
                assert remaining == 52
        else:
            print(m, len(pairs) // 2, 'pairs checked')
