"""codex-8e3d, #795. Exact word, matrix, radius and bounded membership checks."""

from collections import Counter, deque
from itertools import product

# A syllable is e for a^e or 5+e for b^e, 1 <= e <= 4.
neg = tuple(5 + 10*(c//5) - c for c in range(10))


def inverse(w):
    return tuple(neg[c] for c in reversed(w))


def multiply(x, y):
    i = 0
    while i < min(len(x), len(y)) and x[-1-i] == neg[y[i]]:
        i += 1
    x, y = x[:len(x)-i], y[i:]
    if x and y and x[-1]//5 == y[0]//5:
        c = 5*(y[0]//5) + (x[-1] + y[0]) % 5
        assert c % 5
        return x[:-1] + (c,) + y[1:]
    return x + y


def word(*args):
    out = ()
    for w in args:
        for c in w:
            out = multiply(out, (c,))
    return out


def midpoint(w):
    return word((w + w[::-1])*2, w)


def spelling(w):
    letters = ["", "a", "aa", "AA", "A", "", "b", "bb", "BB", "B"]
    return "".join(letters[c] for c in w)


def marks():
    x, y = (1, 6, 1), (8, 2, 8)
    a = midpoint(x + inverse(y))
    c = midpoint(inverse(y) + inverse(x))
    h = word(a, inverse(c))
    r, q = word(x, inverse(y*2), x), word(inverse(y), inverse(x*2), inverse(y))
    for w, v in [(a, r), (c, q)]:
        assert word(w, w[::-1]) == word(v*5)
        assert len(v) == 11 and len(word(v*5)) == 51
    assert len(h) == 52

    m = word(inverse(x*2), y, x, y, x, inverse(y*2))
    t = word(inverse(y*2), inverse(m), a, y*2)
    assert len(t) == 42 and len(word(t, q, inverse(t))) == 77
    for i, size, after, radius in [(13, 27, 40, 73), (28, 57, 42, 69)]:
        v = word(t[:i], inverse(t[i:i+2]), inverse(t[:i]))
        t = word(v*5, t)
        assert (len(v), len(t), len(word(t, q, inverse(t)))) == (size, after, radius)
    assert spelling(t) == "ABAbbAAbbABAbbAAbbABAABAbbAABAAbbabaabaBBaabaabaaBBabaabaBBaaBB"
    print("conjugator", spelling(t), "root", spelling(word(t, q, inverse(t))))
    return h, t


def apply(a, x):
    return ((a[0] if x & 1 else 0) ^ (a[1] if x & 2 else 0)
            ^ (a[2] if x & 4 else 0) ^ (a[3] if x & 8 else 0))


def matrix_test():
    orbit = (1, 2, 4, 8, 15)  # z^0 through z^4, in the first four as basis

    def times(a, j):
        return tuple(apply(a, orbit[(i+j) % 5]) for i in range(4))

    def fixes(a, v):
        x = v
        for _ in range(5):
            x = apply(a, x)
        return x == v

    survivors = {a for a in product(range(16), repeat=4)
                 if all(fixes(times(a, j), v) for j in range(5) for v in (1, 15))}
    assert survivors == {times(orbit[:4], j) for j in range(5)}
    print("binary matrices", 16**4, "survivors", len(survivors))


def radii():
    delta = 447  # LayerDiameter.cpp
    step = 2*delta + 1
    test = step + 2*52
    b = 51 + 2*52
    d = 2*51 + 2*b
    cap = 5*(test+51) + d
    assert (step, test, b, d, cap) == (895, 999, 155, 412, 5662)
    assert d + 4*test + 51 <= cap  # centered powers, d first
    loop = 2*delta + 5*6
    assert (loop, delta + loop) == (924, 1371)
    assert d + 2*test + b + 2*(delta+loop) == 5307 <= cap


def powers(z, cap):
    # All moves v^-5 z of length <= cap. The common prefix determines
    # the stem and all but at most two syllables of the cyclic period.
    n = len(z)
    slack = cap-n
    assert 0 <= slack <= 8
    for m in range(2, (cap+n)//5 + 1, 2):
        for h in range(-1, (cap+n-5*m-1)//2 + 1):
            # h=-1 is the cyclically reduced case.
            length = 5*m if h < 0 else 5*m+1+2*h
            start = h+1
            keep = (length-slack)//2
            assert keep >= start and keep >= start+m-2
            if keep > n:
                continue
            end = min(keep, start+5*m-int(h >= 0))
            if any(z[i] != z[i-m] for i in range(start+m, end)):
                continue
            opts = [z[start:min(keep, start+m)]]
            for i in range(keep, start+m):
                color = (z[0]//5 + i) % 2
                opts = [w + (5*color+e,) for w in opts for e in range(1, 5)]
            for u in opts:
                if h < 0:
                    v = u*5
                else:
                    tail = multiply(u[-1:], inverse(z[h:h+1]))
                    if not tail:
                        continue
                    v = z[:start] + (u*5)[:-1] + tail + inverse(z[:h])
                assert len(v) == length
                out = multiply(inverse(v), z)
                if len(out) <= cap:
                    yield out


def bounded_search(h, t):
    cap = 48
    todo, seen = deque([t]), {t}
    while todo:
        z = todo.popleft()
        assert 40 <= len(z) <= cap
        moves = [inverse(z), inverse(z[::-1]), multiply(h, z), multiply(inverse(h), z)]
        moves.extend(powers(z, cap))
        for y in moves:
            if len(y) <= cap and y not in seen:
                seen.add(y)
                todo.append(y)
    sizes = Counter(map(len, seen))
    assert len(seen) == 22428 and min(sizes) == 40
    print("bounded component", len(seen), sorted(sizes.items()))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    radii()
    matrix_test()
    bounded_search(*marks())
