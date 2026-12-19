"""Short witnesses and the 25-point conjugation test. codex-8e3d, #72.

Use the coordinates verified by rhs.mjs. Run with Python 3 and assertions.
"""
import json
from itertools import product
from pathlib import Path

if not __debug__:
    raise SystemExit("Enable assertions.")
forms = json.loads((Path(__file__).parent / "forms.json").read_text())
zero = (0,) * 6
e = (1, 3, 1, 0, 0, 0)
field = range(5)


def combine(a, x, b, y):
    return tuple((a*u + b*v) % 5 for u, v in zip(x, y))


def line(v):
    a, b, c, d, h, j = v
    return ((a-c-j) % 5, (b+2*c+d+h+2*j) % 5)


def marker(i, j):
    return forms[5*(i % 5) + j % 5][0]


# The two moments and the orbit of e under A/A'.
orbit = set()
for i, j in product(field, repeat=2):
    assert line(marker(i, j)) == ((1+j) % 5, -j % 5)
    moved = combine(1, marker(i, j), 3, marker(i+1, j-1))
    orbit.add(combine(1, moved, 1, marker(i-1, j-2)))
assert len(orbit) == 25 and e in orbit
v0, v1 = line(marker(0, 0)), line(marker(1, -1))
assert (v0, v1) == ((1, 0), (0, 1))

# A unique v with first coordinate zero per plane. Include all changes
# of basis preserving the bracket. See notes/RIGHTSIDES.md.
partners = {}
for tail in product(field, repeat=5):
    v = (0,) + tail
    if line(v) != (3, 4):
        continue
    for a, b, c, d in product(field, repeat=4):
        if (a*d-b*c) % 5 == 1:
            partners.setdefault(combine(a, e, b, v), set()).add(combine(c, e, d, v))
assert len(partners) == 2504 and sum(map(len, partners.values())) == 15000
assert all(combine(0, u, -1, u) in partners[v] for u in partners for v in partners[u])

# Schreier labels for the x and z = x p^{-1} edges, then double steps.
edges = {}
for i, j in product(field, repeat=2):
    v = zero
    for k in range(1, j+1):
        v = combine(1, v, 1, marker(-i-1, -k))
    for h in "xz":
        ii, jj = (i+1) % 5, (j-(h == "z")) % 5
        edges[i, j, h] = (ii, jj, v)
        edges[ii, jj, h.upper()] = (i, j, combine(0, v, -1, v))
for i, j, h in product(field, field, "xzXZ"):
    a, b, v = edges[i, j, h]
    k, l, w = edges[a, b, h]
    edges[i, j, h+h] = (k, l, combine(1, v, 1, w))


def scan(limit):
    best = {}

    def visit(i, j, v, s, cost, side):
        if i == j == 0 and v in partners and (v not in best or cost < best[v][0]):
            best[v] = cost, s
        for h in side:
            for syllable in (h, h+h):
                new_cost = cost + 2*(side == "zZ") + len(syllable)
                if new_cost > limit:
                    break
                a, b, t = edges[i, j, syllable]
                visit(a, b, combine(1, v, 1, t), s+syllable, new_cost,
                      "xX" if side == "zZ" else "zZ")

    for side in ("xX", "zZ"):
        visit(0, 0, zero, "", 0, side)
    return best


best = scan(22)
assert min(best.values())[0] == 10
assert best[e] == (22, "xxzzxzxxzXXzxx")
assert min(best[v] for v in partners[e] if v in best) == (10, "xzzXZZ")
pairs = sorted((best[u][0] + best[v][0], best[u], best[v], u, v)
               for u in best for v in partners[u] if v in best)
assert pairs[0][:3] == (27, (13, "XXzzXZZXX"), (14, "ZZXXzxxz"))
assert pairs[0][3:] == ((4, 0, 1, 1, 1, 0), (0, 2, 3, 4, 4, 0))
assert sum(row[0] == 27 for row in pairs) == 4
print("Minimum pair", pairs[0], "fixed vector", best[e])

# Triangular set of ten points. Certify the order-five line deductions.
points = set(product(field, repeat=2))
lines = [{(x, (m*x+b) % 5) for x in field} for m, b in points]
lines += [{(x, y) for y in field} for x in field]
known = {(i, j) for i, j in points if i+j <= 3}
assert len(known) == 10
for v in [(4, 0), (4, 4), (0, 4)]:
    assert any(line_set - known == {v} for line_set in lines)
    known.add(v)
cycle = [(4, 1), (3, 1), (2, 3), (3, 4), (4, 3), (3, 2), (1, 3), (1, 4), (3, 3)]
assert len(cycle) % 2 == 1
for u, v in zip(cycle, cycle[1:] + cycle[:1]):
    assert any(line_set - known == {u, v} for line_set in lines)
known.update(cycle)
for v in sorted(points - known):
    assert any(line_set - known == {v} for line_set in lines)
    known.add(v)
assert known == points
print("All 25 points forced by the triangle and nine-cycle.")
