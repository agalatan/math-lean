"""codex-8e3d · #252. Nielsen orbits of the two remaining pentagons."""
from itertools import combinations, product
from math import comb

from Cut import J2, image
from StarFamily import L, cycle
from StarReflect import inv, tau

F = range(5)
I = (1, 0, 0, 1)
PROFILE = {J2: (0, 2, 4, 4, 2), L: (0, 0, 4, 4, 0)}


def multiply(m, n):
    a, b, c, d = m
    e, f, g, h = n
    return tuple(x % 5 for x in (a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h))


def det(m):
    a, b, c, d = m
    return (a*d-b*c) % 5


def sub(w, x, y):
    table = dict(a=x, b=y, A=inv(x), B=inv(y))
    return ''.join(table[c] for c in w)


def matrix(x, y):
    return tuple((w.count(c)-w.count(c.upper())) % 5
                 for c in 'ab' for w in (x, y))


def representatives():
    words = {I: ('a', 'b')}
    pending = [I]
    for m in pending:
        for x, y in (('ab', 'b'), ('a', 'ba'), ('b', 'a')):
            k = multiply(matrix(x, y), m)
            if k not in words:
                words[k] = tuple(sub(w, x, y) for w in words[m])
                assert matrix(*words[k]) == k
                pending.append(k)
    assert len(words) == 240
    reps = {}
    for m, pair in words.items():
        reps.setdefault((m[1], m[3], det(m)), pair)
    assert len(reps) == 48
    return reps


def row(w):
    result = []
    for shift, linear, v in image(w):
        assert shift == linear == 0
        result.append(tuple(sum(comb(k, j)*x for k, x in enumerate(v)) % 5
                            for j in range(4)))
    c = result[0][2]
    assert all(v[:3] == (0, 0, c) for v in result)
    return c, [v[3] for v in result]


def possible(w, z):
    # q z = w q. Keep the two exponent sums and the ab coefficient of q.
    cases = set(product(F, repeat=3))
    for m in (1, 2):
        c, d = row(sub(w, 'a', 'b'+'a'*m))
        e, f = row(sub(z, 'a', 'b'+'a'*m))
        assert e == c
        keep = set()
        for r, s, area in cases:
            u = r+m*s
            diff = [(d[i]-f[(i-u) % 5]) % 5 for i in F]
            moments = [0, 4*s, 2*s+8*(area+m*comb(s, 2))]
            if not c and any(diff):
                continue
            if all((sum(i**n*diff[i] for i in F)-c*t) % 5 == 0
                   for n, t in enumerate(moments)):
                keep.add((r, s, area))
        cases = keep
    return cases


def check():
    reps = representatives()
    profiles = set()
    for w, values in PROFILE.items():
        assert cycle(sub(w, 'aB', 'b')) == cycle(w)
        assert cycle(tau(w)) == cycle(inv(w))
        for (i, j, sign), pair in reps.items():
            assert row(sub(w, *pair))[0] == sign*values[i] % 5
            v = tuple(sign*values[(a*i+b*j) % 5] % 5 for a, b in product(F, repeat=2))
            assert any(v)
            profiles.add(v)
        assert possible(w, w) == {(0, 0, 0)}
        assert possible(w, w.swapcase()) == set()
    assert len(profiles) == 48  # each profile occurs twice, v and -v
    independent = opposite = 0
    for (i, j, s), (k, l, t) in combinations(reps, 2):
        if s == t:
            continue
        if (i*l-j*k) % 5:
            independent += 1
            assert s*PROFILE[J2][i] % 5 != t*PROFILE[J2][k] % 5
        elif (i+k) % 5 == (j+l) % 5 == 0:
            opposite += 1
    assert (independent, opposite) == (480, 24)
    print("Two orbits of 48, 48 nonzero profiles, all sign ambiguities separated.")
    print("Both centralizers have trivial class-two image.")
    print("Comparisons per orbit:", independent, "independent and", opposite, "inverse.")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable Python assertions')
    check()
