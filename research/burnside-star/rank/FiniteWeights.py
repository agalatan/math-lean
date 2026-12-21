# research/burnside-star/rank/FiniteWeights.py
# codex-2127 · #226. Generate the rows for the regular finite cover.
import json
from collections import defaultdict

from FixedSection import (add, constraints, crossings, drift, inverse,
                          offset, reduce_word, shear, starts, weighted_loops)


def rows():
    edges = list(constraints())
    h = (-2, 1, 3)
    assert (0, 1, inverse(h), 0) in edges

    def edge(v, t, u):
        return next(w for x, i, w, y in edges if (x, i, y) == (v, t, u))

    # Paths from (0,0) to (v,0).
    paths = {0: (), 3: h + edge(0, 1, 3), 5: edge(0, 0, 5)}
    paths[6] = paths[3] + inverse(edge(6, 0, 3))
    partial = [()]
    for i in range(5):
        partial.append(reduce_word(partial[-1] + shear(h, i)))

    singletons = []
    bins = defaultdict(lambda: [[], []])
    for (j, point), occurrences in sorted(crossings().items()):
        for v, y, sign, w in occurrences:
            if v not in starts:
                continue
            p = reduce_word(paths[v] + w)
            if j == 2 and len(occurrences) == 1:
                assert y[0] != 0
                singletons.append(p)
                continue
            # At cuts 1 and 3 adjacent to a possible fixed vertex,
            # and on the central cut, ask for exact cancellation.
            if j == 2 or (j in (1, 3) and y[0] == 0):
                t = 0
            else:
                t, = (i for i in range(5) if add(y, drift[j], i) == point)
            key = j, add(y, drift[j], t)
            path = reduce_word(partial[t] + shear(p, t) + offset(j, t))
            bins[key][int(sign < 0)].append(path)
    assert len(singletons) == 16
    assert all(len(pos) == len(neg) and len(pos) in (1, 2)
               for pos, neg in bins.values())
    return dict(loops=weighted_loops(), bins=list(bins.values()), singles=singletons)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    print(json.dumps(rows()))
