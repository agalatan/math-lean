# codex-8e3d, #635
"""Exact counts for BINARYCYCLES.md. Assumes the restricted group order."""
from collections import defaultdict
from functools import lru_cache
from itertools import product
from math import comb

letters = range(1, 5)
length = (0, 1, 2, 2, 1)
unit = (0, 1, 1, 1, 1)
rank = 1 + 3*5**33


def change(w):
    u, a, b, _, _, v = w
    return ((u-b) % 5, 5-a, 5-b, 5-a, 5-b, (v-a) % 5)


def key(w, t, costs):
    # First type t, 0 = x. Zero entries are deleted.
    return (sum(costs[i] for i in w), sum(i != 0 for i in w),
            sum(length[i] for i in w), sum(length[i] for i in w[t::2]))


def forbidden(costs, t, lex):
    for u, a, b, v in product(letters, repeat=4):
        w = (u, a, b, a, b, v)
        def order(v):
            c = key(v, t, costs)
            return (c[:2], v) if lex else c
        if order(change(w)) < order(w):
            yield w


def count(costs, radius, allowed, lex=False, orbit=False):
    # The state is the longest suffix that is a proper prefix of a
    # forbidden word, the next type and the number of matches still allowed.
    bad = [set(forbidden(costs, t, lex)) for t in (0, 1)]
    for t in range(0 if lex else 2):
        for w in bad[t]:
            assert tuple(5-c for c in reversed(w)) in bad[1-t]
    prefixes = {w[:i] for row in bad for w in row for i in range(6)}

    def step(p, t, left):
        for c in letters:
            q = p + (c,)
            if q in bad[1-t]:
                if left:
                    dest = ((), 1-t, left-1)
                else:
                    continue
            else:
                while q not in prefixes:
                    q = q[1:]
                dest = (q, 1-t, left)
            yield (costs[c], dest)

    # Cache tuples of transitions, not generators.
    moves = lru_cache(None)(lambda p, t, left: tuple(step(p, t, left)))
    rows = [defaultdict(int) for _ in range(radius+1)]
    if orbit:
        assert lex and not allowed
        for wlen in range(6):
            for w in product(letters, repeat=wlen):
                if wlen == 5:
                    a,b,c,d,v = w
                    z = change((0,)+w)[1:]
                    if (a,b) == (c,d) and (key(z,1,costs)[:2],z) < (key(w,1,costs)[:2],w):
                        continue
                p = w
                while p not in prefixes:
                    p = p[1:]
                if (price := sum(costs[i] for i in w)) <= radius:
                    rows[price][p,1-wlen%2, -1 if wlen < 5 else 0] += 1
    else:
        for t in (0, 1):
            rows[0][(), t, allowed] = 1
    totals = []
    for n, row in enumerate(rows):
        totals.append([sum(v for (_, t, _), v in row.items() if t == end)
                       for end in (0, 1)])
        for state, v in row.items():
            if state[2] == -1:
                continue
            for delta, nxt in moves(*state):
                if n+delta <= radius:
                    rows[n+delta][nxt] += v
        row.clear()
    return totals


def rectangle():
    for costs, r, upper in [(unit, 39, 317432917885678225015300),
                            (length, 54, 313100422395912695567364)]:
        rows = count(costs, r, 1)
        n = sum(sum(row) for row in rows[1:])
        assert n == 2*upper < 2*rank
        print("radius", r, "span <=", n//2, "shortfall", rank-n//2)



def power_bound(radius):
    # Number of strings of prescribed parity and signed length, for one first type.
    seq = [[1, 0]]
    for n in range(1, radius//5+1):
        seq.append([sum(seq[n-length[c]][1-p] for c in letters if length[c] <= n)
                    for p in (0, 1)])
    total = sum(v[0] for v in seq[3:])  # cyclic, even number of syllables
    rows = count(length, radius//2, 0, lex=True)
    for h, row in enumerate(rows):
        for a,b in product(letters,repeat=2):
            c = length[(a+b) % 5]
            if not c:
                continue
            for n in range(1, len(seq)):
                if n+c > 2 and 2*h+5*n+length[a]+length[b]+4*c <= radius:
                    choices = sum(row)*seq[n][1]
                    assert choices % 2 == 0
                    total += choices//2
    assert total == 81312928512714618757296
    assert rank-total-2*(5**33-1) == 35102393314220195695832
    print("power length", radius, "extra", total, "balance", rank-total-2*(5**33-1))


def reductions(t, both):
    # A true flag means one occurrence already eliminates the root.
    bad = {}
    for u, a, b, v in product(letters, repeat=4):
        w = (u, a, b, a, b, v)
        z = change(w)
        if (key(z, t, length), z) < (key(w, t, length), w):
            assert key(z, t, length)[1] <= 6
            if key(z, t, length) == key(w, t, length):
                assert tuple(map(length.__getitem__, z)) == tuple(map(length.__getitem__, w))
            bad[w] = length[a] == length[b] == 1 and (both or a == b)
    return bad


def mixed(both, signed, syllables):
    bad = [reductions(t, both) for t in (0, 1)]
    prefixes = {w[:i] for row in bad for w in row for i in range(6)}

    @lru_cache(None)
    def moves(p, t, age):
        out = []
        for c in letters:
            q = p + (c,)
            n = min(age+1, 6) if age else 0
            if q in bad[1-t]:
                if bad[1-t][q] or age == 6:
                    continue
                n = n or 1
            while q not in prefixes:
                q = q[1:]
            out.append((length[c], q, 1-t, n))
        return out

    tot = [0, 0, 0]
    row = {(0, (), t, 0): 1 for t in (0, 1)}
    for m in range(1, max(signed, syllables)+1):
        more = defaultdict(int)
        for (price, p, t, age), v in row.items():
            for delta, q, s, new_age in moves(p, t, age):
                r = price + delta
                if r <= signed or m <= syllables:
                    more[r, q, s, new_age] += v
        row = more
        for (r, _, _, _), v in row.items():
            tot[0] += v * (r <= signed)
            tot[1] += v * (m <= syllables)
            tot[2] += v * (r <= signed and m <= syllables)
    correction = 0
    for k in range(max(signed, syllables)//2+1):
        for j in range(k+1):
            for z in (1, 2):
                if 2*k+1 <= syllables or 2*k+2*j+z <= signed:
                    correction += 2 * 4**k * comb(k, j)
    print("counts", *tot, "correction", correction)
    upper = (tot[0]+tot[1]-tot[2])//2 + correction
    bound = rank-(1+both)*(5**33-1)-upper
    print("mixed", upper, "shortfall", bound)
    return upper, bound


def check_short():
    # Compare against a literal scan of all signed words through cost eight.
    for costs, radius in [(length, 8), (unit, 7)]:
        bad = [set(forbidden(costs, t, False)) for t in (0, 1)]
        brute = [[0, 0] for _ in range(radius+1)]
        for m in range(radius+1):
            for w in product(letters, repeat=m):
                price = sum(costs[c] for c in w)
                if price > radius:
                    continue
                for t in (0, 1):
                    hits = [i for i in range(m-5) if w[i:i+6] in bad[(t+i)%2]]
                    if not hits:
                        brute[price][(t+m)%2] += 1
        assert brute == count(costs, radius, 0)
    # With one match allowed the first excluded 12-syllable words
    # must have two consecutive forbidden blocks.
    n = sum(count(unit, 12, 1)[12])
    assert n == 2*4**12-sum(len(row)**2 for row in bad)


if __name__ == "__main__":
    check_short()
    rectangle()
    power_bound(117)
    assert mixed(False, 54, 0) == (230869981882435466989284, 1960661771434161916968)
    assert mixed(True, 53, 38) == (116133997783278215740929, 281324043656598712199)
    n = sum(sum(row) for row in count(length, 54, 0, lex=True, orbit=True))
    assert n == 115767667713207465204232
    assert 5**33-n == 647654113727349248893
    print("x-orbits covered and missing:", n, 5**33-n)
