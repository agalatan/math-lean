"""The two reflection tests of research/burnside-star/rank/StarOrbit.md, section 2, as words in a, b.

t, u, v, w, x = a^k b a^-k for k = 0..4; tau fixes a and inverts b.  The comparisons J2^v = y_i^5 in G_5 for the two
conjugators compatible with the reflection are equivalent to tau(f_i) = f_i, that is to f_i * reverse(f_i) = 1
(tau(f)^-1 is f read backwards on these letters).  Prints the cyclically reduced words (exponents in -2..2)."""
idx = {'t': 0, 'u': 1, 'v': 2, 'w': 3, 'x': 4}


def norm5(w):
    out = []
    for ch in w:
        e = 1 if ch.islower() else -1
        g = ch.lower()
        if out and out[-1][0] == g:
            out[-1][1] = ((out[-1][1] + e + 2) % 5) - 2
            if out[-1][1] == 0:
                out.pop()
        else:
            out.append([g, e])
    return ''.join((g if e > 0 else g.upper()) * abs(e) for g, e in out)


def expand(f):
    return norm5(''.join('a' * idx[c.lower()] + ('b' if c.islower() else 'B') + 'A' * idx[c.lower()] for c in f))


for name, f in (('f1', 'WvuxxwxTwXXttuXvXuuXvXuuXVV'), ('f2', 'WvuxxwxTwXXTwUUwTwUUwTwU')):
    c = expand(f + f[::-1])
    while len(c) > 1 and c[0] == c[-1].swapcase():
        c = c[1:-1]
    print(name, len(f), len(expand(f)), len(c), c)
