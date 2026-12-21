"""codex-8e3d, #283. Exact cyclic boundary tests for SinglePeriod.md."""

from itertools import groupby, product

if not __debug__:
    raise RuntimeError("Enable assertions")

word = "aabABABaBBabAbABababABBABaBabAABabbabAbbAB"
groups = [(c, list(g)) for c, g in groupby(word, str.lower)]
assert [c for c, _ in groups] == list("ab" * 18)
turns = [sum(1 if x.islower() else -1 for x in g) % 5 for _, g in groups]
n = len(turns)
assert all(turns) and all(sum(turns[i::2]) % 5 == 0 for i in (0, 1))


def common(i, j, sign):
    for k in range(n):
        if (turns[(i+k) % n] - sign*turns[(j+sign*k) % n]) % 5:
            return k
    return n


assert max(common(i, j, 1) for i in range(n)
           for j in range(i % 2, n, 2) if i != j) == 3
assert max(common(i, j, -1) for i in range(n)
           for j in range(i % 2, n, 2)) == 3


def period_test(m):
    # No condition on the turns at the two ends of an arc.
    bound = [m+1+common(i+1, i+1+m, 1) for i in range(n)]
    best_open = best_closed = -1000
    for start in range(n):
        best = {start: 0}
        for _ in range(n):
            new = {}
            for i, score in best.items():
                for length in range(1, bound[i]+1):
                    end = (i+length) % n
                    new[end] = max(new.get(end, -1000), score+length-3*m//2)
            best = new
            best_open = max(best_open, max(best.values()))
            best_closed = max(best_closed, best.get(start, -1000))
    return best_open, best_closed


for period, expected in [(4, (1, -6)), (6, (0, -9)), (8, (0, -12))]:
    result = period_test(period)
    assert result == expected
    print(period, "open, closed", result)

# State before a turn records labels in the current and opposite colors.
states = list(product(range(1, 5), repeat=2))


def step(scores, z):
    out = {}
    for (x, y), w in scores.items():
        if x == z:
            out[y, x] = max(out.get((y, x), -1000), w+1)
        for u, v in states:
            loss = 2 if (x+u) % 5 != z else int((y+v) % 5 != 0)
            out[v, u] = max(out.get((v, u), -1000), w-2-loss)
    return out


extremal = []
for start in range(n):
    scores = dict.fromkeys(states, 0)
    for length in range(1, n+2):
        if length > 1:
            scores = step(scores, turns[(start+length-1) % n])
        if length == n+1:
            assert max(scores.values()) <= -3
            break
        w = max(scores.values()) - 2
        assert w <= 2
        if w == 2:
            extremal.append((start, length))
assert extremal == [(1, 5), (8, 5), (8, 10), (13, 5), (20, 5)]
print(2, "extremal open runs", extremal)

print('Every 36 successive transitions have weight at most -3')
