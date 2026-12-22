# research/burnside-factors/Defects.py
"""codex-2127 · #624. Integer endpoint checks and a free telescoping replay."""
from itertools import product
from pathlib import Path
import re
from runpy import run_path

source = Path(__file__).resolve().with_name("MorseArcs.py")
morse = run_path(str(source))
base = morse["g"]
turns, weights, charges = morse["turns"], morse["cost"], morse["charges"]
directions, opposite = base["directions"], base["opposite"]
symbols = [*weights, *directions]
rate, cap = 2400, 28800  # units 1/2000
assert rate*50 == 120000 and 2*cap + rate == 60000


def windows():
    x, y = "x", "y"
    for _ in range(8):
        x, y = x+y, y+x
    assert len(morse["factors"](x[:8], 2)) == 4
    runs = tuple(len(r[0]) for r in re.finditer(r"(.)\1*", x))[1:-1]
    assert set(runs) == {1, 2}
    return sorted(morse["factors"](runs, 13))


def ordinary(i, j, t):
    """Endpoint bound on the third ray, assuming no alignment."""
    assert i != j
    if isinstance(i, int) and isinstance(j, int):
        return base["covers"](i, j, 1-t)
    if isinstance(i, int):
        return charges[i, 1-t, j]
    if isinstance(j, int):
        return charges[j, 1-t, i]
    return 24000 if i[1-t] == j[1-t] else 12000


def corners(t):
    # Each tuple is (incoming read outwards, outgoing, turn).
    return [(opposite(p), p, p[t]) for p in directions] + [
        (i, k, d) for (i, s), row in turns.items() if s == t
        for d, k in row.items()]


def cubic():
    for t in (0, 1):
        for (i, j, d), (k, l, e) in product(corners(t), repeat=2):
            a = -(d+e) % 5
            if a in (1, 2) and j != k:
                yield t, a, i, l, 60000-ordinary(j, k, t)


def matches(raw, t):
    # raw[1] is the starting corner. The last two entries suffice to
    # determine the last triple and detect an eleventh matched edge.
    for i in symbols:
        k, total = i, 0
        for n in range(1, 11):
            core = isinstance(k, int)
            total += rate + (2*weights[k] if core else 12000)
            yield n, i, k if core else opposite(k), total
            s, d = (t+n) % 2, raw[n+1]
            if core:
                k = turns[k, s].get(d)
                if k is None:
                    break
            elif k[s] != d:
                break
        else:
            raise AssertionError("match longer than ten edges")


lang = windows()
triples = sorted({w[:3] for w in lang})
assert all(w[n:n+3] in triples for w in lang for n in range(11))
states = list(product((0, 1), triples, symbols))
index = {v: 2*i for i, v in enumerate(states)}


def inequalities():
    # f and -g are consecutive vertices. h[j] <= h[i] + b.
    z = 2*len(index)
    for i in index.values():
        yield z, i, cap
        yield i+1, z, cap
    for t, a, i, l, b in cubic():
        for w in triples:
            if w[1] == a:
                yield index[t, w, l]+1, index[t, w, i], b
    for w, t in product(lang, (0, 1)):
        for n, i, j, total in matches(w, t):
            yield index[t, w[:3], i], index[(t+n) % 2, w[n:n+3], j]+1, -total


def solve():
    rows = sorted(set(inequalities()))
    h = [0]*(2*len(index)+1)
    for _ in range(100):
        stable = True
        for i, j, b in rows:
            if h[j] > h[i]+b:
                h[j] = h[i]+b
                stable = False
        if stable:
            break
    assert stable
    print("windows, states, inequalities:", len(lang), len(index), len(rows))
    return ({v: h[i]-h[-1] for v, i in index.items()},
            {v: h[-1]-h[i+1] for v, i in index.items()})


def verify(f, g):
    # Substitute directly, including every possible shorter stop.
    assert max(max(f.values()), max(g.values())) <= cap
    lengths = set()
    for w, t in product(lang, (0, 1)):
        for n, i, j, total in matches(w, t):
            lengths.add(n)
            assert f[t, w[:3], i]+g[(t+n) % 2, w[n:n+3], j] >= total
    for t, a, i, l, b in cubic():
        for w in triples:
            if w[1] == a:
                assert f[t, w, i]+g[t, w, l] <= b
    print("matched lengths, cap:", sorted(lengths), max(max(f.values()), max(g.values())))


def telescope():
    # The inserted strings stand for abstract multiples of the fifth power
    # of one free letter. No actual padded relation is assumed in this test.
    def inv(w):
        return w[::-1].swapcase()

    for k in (5, 6):
        x, y = "x", "y"
        for _ in range(k):
            x, y = x+y, y+x
        w = x+y+y+x+y
        n = sum(c != d for c, d in zip(w, w[1:]+w[:1]))
        assert 3*n == 10*2**k + 2*(-1)**k
        pads = ["z"*(5*(1+j % 7)) for j in range(len(w))]
        root = "".join(c+p for c, p in zip(w, pads))
        stack = []
        for j, p in enumerate(pads*5, 1):
            prefix = (w*5)[:j]
            for c in prefix+p+inv(prefix):
                if stack and stack[-1] == c.swapcase():
                    stack.pop()
                else:
                    stack.append(c)
        assert "".join(stack) == root*5+inv(w*5)
        print("depth, cyclic syllables, factors:", k, n, 5*len(w))


verify(*solve())
telescope()
