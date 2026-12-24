"""Fourteen-turn overlaps for the Shift pair. codex-8e3d, #913.

Run with assertions enabled in a full checkout. See Fourteen.md for
the graph proof and the scope of the exact computation.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from pathlib import Path
import runpy

if not __debug__:
    raise SystemExit("Run with assertions enabled")
here = Path(__file__).resolve().parent
triple = runpy.run_path(str(here / "TripleWalk.py"))
geo = runpy.run_path(str(here / "Geodesic.py"))
tw, it = triple["tw"], triple["it"]


def score(m, entries):
    # Six times the cell rewards, minus six times the diagonal charge.
    def reward(x):
        return 6*(x > 0) + (6-6//m+(m == 3))*x - 3*max(0, x-2)
    pairs = sum(entries)**2 - sum(x*x for x in entries)
    return sum(map(reward, entries)) - (6//m)*pairs


# Every diagonal has four entries. Their order does not affect the score.
local = {}
for m in (1, 2, 3):
    best = max(score(m, p) for p in combinations_with_replacement(range(4), 4))
    local[m] = 4*Q(best, 6)
assert local == {1: 4, 2: 8, 3: 14}


def constants(group):
    rows = {x for w in group for x in tw.orbit(w)}
    assert len(rows) == 36
    prefixes = Counter(x[:5] for x in rows)
    multiplicity = {}
    for digits in product("1234", repeat=5):
        s = "".join(digits)
        a, b, c = (s[i] == s[i+2] for i in range(3))
        multiplicity[s] = 1 + (b and a != c) + prefixes[s]
    subtotal = sum(local[m] for m in multiplicity.values())
    # A periodic 5-tuple sits on a decagon. Its complementary
    # four-edge arc begins a twelve-cycle with equal outer turns.
    periodic = {t for t in multiplicity if t[:3] == t[2:]}
    assert len(periodic) == 16 and all(multiplicity[t] == 1 for t in periodic)
    starts = sum(x[0] == x[2] for x in rows)
    assert starts <= 6
    loss = 4*len(periodic)-starts
    for s in multiplicity:
        rotations = {s[i:]+s[:i] for i in range(5)}
        if s == min(rotations) and periodic.isdisjoint(rotations) and all(multiplicity[t] == 1 for t in rotations):
            loss += 1
    return subtotal, loss


results = [constants(g) for g in triple["large"]]
assert len(results) == 20
limit = max(a-b for a, b in results)
assert limit == 4446
print("unadjusted and orbit deductions", sorted(Counter(results).items()))
print("J14 <= J16/3 +", limit)


def cyclic(length):
    p = geo["p"]
    r = it.even(p[length])
    for i in range(2, length, 2):
        r = it.add(r, it.even(p[i]), -3)
    return r


r, d = Q("5.116336"), geo["d7"]
assert d == Q("24.1666")
c14, c16 = cyclic(14), cyclic(16)


def reduce_pencil(f):
    y = it.add(c16, it.product([d, -1], [0, 1], it.h(r), f, f), Q(1, 9))
    assert len(y) <= 8
    slope = y[7] if len(y) == 8 else Q(0)
    z = it.add(y, c14, -slope)
    assert len(z) == 7 and z[6] > 0
    return z, slope


def tau(z, j):
    return it.expect(z, [1, 5, 45, 485, 5725, 71525, 929805+5*j])


z, slope = reduce_pencil([Q("4.8356"), (d-(6*r-274)/9-64)/2, 1])
assert slope == 0 and tau(z, 24) < 0
print("J12 <= 24, margin >", int(-tau(z, 24)))

z, slope = reduce_pencil([Q("5.251295"), Q("-6.508983"), 1])
assert 0 < slope < 3
k = min(triple["counts"])
assert k == 912
margin = 5*k - tau(z, 36) - 5*slope*(limit+Q(k, 3))
print("J12 = 36, slope", slope, "margin", margin)
assert margin > Q("3.8")
print("conditional L cutoff", r)
