# research/burnside-positions/Shift/TripleWalk.py
# research/burnside-positions/Shift/TripleWalk.py
"""codex-2127, #734. Uses the Shift certificates and the gluing in Paired/Closed.py."""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Run with assertions enabled")
here = Path(__file__).resolve().parent
sys.path[:0] = [str(here.parent / "Paired"), str(here.parents[1] / "burnside-5/code/shift")]
import Closed
import twelve as tw
import integral as it

raw = b"".join((here / f"cert-{i}.tsv").read_bytes() for i in [1, 2, 3])
assert sha256(raw).hexdigest() == "f2b6db3ef5712fedca8d800726501c6965b2cdf79efe4ba42d85f62f22b78a1f"
excluded = {r.split()[0] for r in raw.decode("ascii").splitlines()}
base = sorted(set(tw.first_rows()) - excluded)
words, edges = tw.graph(base, sorted(set(tw.comparisons(base)) - excluded))
assert len(words) == 330
units = range(1, 5)
# Independent scales apply only to a SINGLE relation. No automorphism needed.
bad = {tw.canonical("".join(str(int(v)*ij[k % 2] % 5) for k, v in enumerate(w)))
       for w in ["122221244442", "132324122221"] for ij in product(units, repeat=2)}
assert len(bad) == 18

def cliques(group, mask):
    yield group
    while mask:
        bit = mask & -mask
        mask ^= bit
        i = bit.bit_length()-1
        yield from cliques(group+(words[i],), mask & edges[i])

def common(group):
    return min(tuple(sorted(tw.canonical(tw.scale(w, j)) for w in group)) for j in units)

large = set()
mask = sum(1 << i for i, w in enumerate(words) if w not in bad)
for group in cliques((), mask):
    weight = sum(len(set(tw.orbit(w))) for w in group)
    if weight < 36:
        continue
    if any("".join(common(part)) in excluded
           for n in range(2, len(group)+1) for part in combinations(group, n)):
        continue
    assert weight == 36
    large.add(common(group))
assert len(large) == 20
powers = {(str(i)+str(j))*5 for i, j in product(units, repeat=2)}
counts = []
for group in sorted(large):
    pool = powers | {x for w in group for x in tw.orbit(w)}
    assert len(pool) == 52
    for _ in range(3):
        pool |= Closed.glued(pool, 14, tw) | Closed.glued(pool, 16, tw)
    counts.append(sum(len(x) == 16 for x in pool))
    print(*group, counts[-1])
assert min(counts) == 912

r, t = Q("5.112068"), Q("0.2715")
f = [Q("3.8043"), (25-t-(6*r-274)/9-64)/2, 1]
# Same nonbacktracking polynomials and cyclic correction as in Closed.py.
p = [[1], [0, 1]]
for j in range(2, 17):
    p.append(it.add([0]+p[-1], p[-2], -5 if j == 2 else -4))
c = it.even(p[16])
for j in range(2, 16, 2):
    c = it.add(c, it.even(p[j]), -3)
y = it.add(c, it.product([25, -1], [t, 1], it.h(r), f, f), Q(1, 9))
assert len(y) == 7 and y[-1] > 0
def bound(j):
    return it.expect(y, [1, 5, 45, 485, 5725, 71525, 929805+5*j])
print("bounds", bound(24), bound(36), float(bound(24)), float(bound(36)))
assert bound(24) < -4145 and bound(36) < 4559 < 5*min(counts)
