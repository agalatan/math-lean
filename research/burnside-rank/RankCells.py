"""codex-2f29. Check the 64 control pairs from FixedFolds.cpp 9."""
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'burnside-factors'))
from FixedMergers import check, cyclic, inv, mu, parse, proof


def reversible(w):
    v, _ = cyclic(w, ())
    return not v or any(v[j:] + v[:j] == v[::-1] for j in range(len(v)))


pairs = set()
sizes = Counter()
radius = 0
for row in sys.stdin:
    if row.startswith('pair9 '):
        t, u = map(parse, row.split()[1:])
        assert t != u
        pairs.add(tuple(sorted((t, u))))
        roots = min((proof(t, u), tuple(inv(r) for r in reversed(proof(u, t)))),
                    key=lambda a: (max(map(len, a)), len(a)))
        check(mu(t) + inv(mu(u)), roots)
        assert all(map(reversible, roots))
        sizes[len(roots)] += 1
        radius = max(radius, max(map(len, roots)))
assert len(pairs) == sum(sizes.values()) == 64
assert radius == 15 and max(sizes) == 7
print('All 64 control pairs use only reversible roots, radius at most', radius)
print('Number of fifths and frequency', sorted(sizes.items()))
