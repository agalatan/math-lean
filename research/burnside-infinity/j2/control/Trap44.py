"""An exact free group product of ten fifth powers with no direct or neutral overlap."""
W = 'BabbABBAbbabbABBAbbaBabbaBBAbABBaBBAbABBabba'
roots = [
    'BabbABBAbbabbABBAbbaBabbaBBAbABBaBBAbabbAbbaBabbABBAbABBabbaBBABBabbaBBAb',
    'BabbABBAbbabbABBAbbaBabbaBBAbabbABBAbABBabbaBBABBabbaBBAb',
    'BabbABBAbbabbABBAbbaBABBabbaBBABBabbaBBAb',
    'BabbABBAbbb',
    'B',
    'bbabbaBBABBabbaBBABBabbbbabbABBAbbabbABBABB',
    'bbabbaBBABBabbaBBABBABBAbbabbABBABB',
    'bbabbaBBABBabbbbabbABBABB',
    'bba',
    'ABBABBABBabba',
]


def reduce(word):
    s = []
    for c in word:
        assert c in 'aAbB'
        if s and s[-1] == c.swapcase():
            s.pop()
        else:
            s.append(c)
    return ''.join(s)


def syllables(word):
    out = []
    for c in word:
        g, e = c.lower(), (1 if c.islower() else -1)
        if out and out[-1][0] == g:
            e += out.pop()[1]
        if e % 5:
            out.append((g, e % 5))
    assert out[0][0] != out[-1][0]
    return out


def overlaps(w, syll):
    n = len(w)
    # A nonincreasing overlap needs k >= ceil(5m/2) in letters.
    # In syllables, merging the two new boundaries can save two more.
    for m in range(1, n // 2):
        if syll and m % 2:
            continue
        k = (5*m + 1) // 2 - int(syll)
        for i in range(n):
            z = w[i:] + w[:i]
            # For thresholds beyond n test even a whole rotation.
            j = min(k, n)
            assert z[m:j] != z[:j-m], (i, m, k)


assert reduce(''.join(r * 5 for r in roots)) == W
S = syllables(W)
assert len(W) == 44 and len(S) == 32
print('letters', W)
print('exponents starting with b', ''.join(str(e) for g, e in S))
for j in (1, 2):
    overlaps(W * j, False)
    overlaps(S * j, True)
    print(f'No direct or neutral overlap for the power {j}.')


def invert(s):
    return s[::-1].swapcase()


def cyclic_reduce(s):
    s = reduce(s)
    while s and s[0] == s[-1].swapcase():
        s = s[1:-1]
    return s


def shorten(w):
    n = len(w)
    for m in range(1, 2*n//5 + 1):
        for i in range(n):
            z = w[i:] + w[:i]
            r = z[:m]
            if r[0] == r[-1].swapcase():
                continue
            k = m
            while k < min(n, 5*m) and z[k] == z[k-m]:
                k += 1
            if 2*k > 5*m:
                t = cyclic_reduce(invert((r*5)[k:]) + z[k:])
                print('rotate left', i, 'root', r, 'overlap', k, 'remaining', len(t))
                return t
    raise ValueError('stuck')


# The Nielsen transformation a -> ab, b -> b has inverse a -> aB, b -> b.
u = cyclic_reduce(''.join(dict(a='ab', A='BA', b='b', B='B')[c] for c in W))
print('After a -> ab and cyclic reduction', u, len(u))
while u:
    u = shorten(u)
