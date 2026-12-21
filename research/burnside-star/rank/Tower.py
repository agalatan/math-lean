# codex-8e3d · #236. Run with Python 3.10+ and assertions enabled.
from collections import Counter
from itertools import product

# Pairs (generator, exponent) with 0 for a and 1 for b.
a, b, B, A, one = (0, 1), (1, 1), (1, -1), (0, -1), (0, 0)
R = a, b, B, A, one
S = a, b, one, B, A


def forms(m):
    # A superset at six syllables, even for arbitrarily large d.
    choices = (1, 4) if m == 4 else (1, 2, 3, 4)
    for h in product(choices, repeat=m):
        if sum(h) % 5:
            for c in product(choices, repeat=m):
                yield tuple(zip(h, c))


def project(word, rule, start=0):
    out = []
    p = start
    for letter, n in word:
        if letter == 0:
            p = (p-n) % 5
        else:
            g, t = rule[p]
            if t:
                out.append((g, t*n))
    assert p == start
    return out


def translation(word):
    # Translation multiplied by 1-zeta^2. The current slope is zeta^p.
    z = [0]*5
    p = 0
    for letter, n in word:
        if letter == 0:
            p = (p+n) % 5
        else:
            z[p] += 1
            p = (p+2*n) % 5
            z[p] -= 1
    assert p == 0 and sum(z) == 0
    return tuple(z)


def score(form, rule):
    word = [item for h, c in form for item in ((1, c), (0, -h))]
    w = project(word*5, rule)
    # The second starting index and final rotation allow for conjugation.
    return max(z[i]-z[i-1] for k in range(5)
               for z in [translation(project(w, R, k))] for i in range(5))


def check():
    assert translation([a, b, b]*5) == (-5, 5, 0, 0, 0)
    w = project([b, A, A, B, A]*5, R)
    assert w == [a, b, A, A, b, a, B, B]
    assert project(w, R) == [b, A, A]
    for m, n, bound in [(1, 16, 0), (2, 192, 4), (3, 3328, 6), (4, 160, 5)]:
        counts = Counter(score(w, R)+score(w, S) for w in forms(m))
        print(2*m, 'syllables, score histogram', sorted(counts.items()))
        assert sum(counts.values()) == n and max(counts) == bound


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    check()
