"""Exact two-projection moment tests for the ordinary pair. codex-8e3d, #60.

The eight-syllable lemma supplies moments 1..4. ten.mjs bounds the
non-free contribution to moment 5 for this particular marking.
"""
from collections import Counter
from fractions import Fraction


def paths(length, side):
    """Free-product distribution for length alternating norm factors."""
    counts = Counter({(): 1})
    for _ in range(length):
        out = Counter()
        for word, count in counts.items():
            out[word] += count
            for power in range(1, 5):
                stem, k = word, power
                if word and word[-1][0] == side:
                    stem, k = word[:-1], (word[-1][1] + power) % 5
                out[stem + ((side, k),) if k else stem] += count
        counts, side = out, 1 - side
    assert sum(counts.values()) == 5 ** length
    return counts


def free_returns(j):
    # Split the 2j factors in two. Inverting the second half starts at d.
    # Both orientations use all five powers with equal multiplicity.
    a, b = paths(j, 0), paths(j, 1)
    return sum(count * b[word] for word, count in a.items())


def determinant(r, offset):
    """Upper bound on the determinant when its upper left entry is positive."""
    mu = [1, 5, 45, 485, 5725, 71575]
    def entry(i):
        return 9 * mu[i+2] + (6*r - 274) * mu[i+1] + (35+r)**2 * mu[i]
    a, b, d = (entry(offset + i) for i in range(3))
    assert a > 0
    return a*d - b*b


SHORT = Fraction(441095, 100000)
CUTOFF = Fraction(4889962, 1000000)
W_CUTOFF = Fraction(251251, 5345)


def replay():
    free = [free_returns(j) for j in range(1, 6)]
    assert free == [1, 9, 97, 1145, 14289]
    assert [5*n for n in free[:4]] == [5, 45, 485, 5725]
    # ten.mjs reports forced.length + 10, the 16 powers and at most one other orbit.
    assert 5 * (free[-1] + 16 + 10) == 71575
    mu = [1] + [5*n for n in free]
    # Lower bound from the 16 forced powers only. In the final test w[3]
    # has a negative coefficient, so this gives an upper bound on the trace.
    mu[-1] += 5 * 16
    assert mu[-1] == 71525
    w = [12*mu[i+2] - 217*mu[i+1] + 785*mu[i] for i in range(4)]
    assert w == [240, -20, -1220, -3300]

    def weighted(m):
        a, b, d = (25*m[i] - m[i+1] for i in range(3))
        return 81*a - 252*b + 196*d  # (25-X)(14X-9)^2

    assert weighted(w) == -5025020 and weighted(mu) == 106900
    assert Fraction(-weighted(w), weighted(mu)) == W_CUTOFF
    assert 30**2 * 5 > 67**2  # 12*(15+5 sqrt(5))/2 > 157
    print('Free returns', free)
    print('W weighted trace ratio at most', -W_CUTOFF)
    for offset, r in enumerate([SHORT, CUTOFF]):
        det = determinant(r, offset)
        assert det < 0
        print('Offset', offset, 'cutoff', r, 'determinant', det)
    assert determinant(Fraction(4889963, 1000000), 1) > 0
    assert Fraction(625, 179) < SHORT < CUTOFF < Fraction(16, 3)


if __name__ == '__main__':
    replay()
