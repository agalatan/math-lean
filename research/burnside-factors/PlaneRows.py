"""codex-8e3d, #329. Centralizer loops in the forward plane."""
from itertools import product

from quarterRows import (collect, comm, conjugate, cyclic, norms, power,
                         red, shift, translates)


def centralizer(j):
    # Before collection a=g and b=n. Afterwards a,b,c,d,e are g_0,...,g_4.
    m, n = "bba", "b"
    g = "a"
    a = collect(comm(m, conjugate(m, n)*2))
    assert a == "ADAedb"
    u = red(power(g, j)+a)
    row = [shift(u, i) for i in range(5)]
    loops = set(row)
    for k, r in product((1, 2, -1, -2), repeat=2):
        loops.add(conjugate(shift(u, 2*k), power(shift(g, k), r)))
    extra = [comm(g, a), "".join(row)]
    extra.extend(comm(u, w) for w in loops if w != u)
    rels = norms() | translates([cyclic(w) for w in extra if cyclic(w)])
    sub = [g] + sorted(loops, key=lambda w: (len(w), w))
    print(j, len(sub), *sub, len(rels), *sorted(rels, key=lambda w: (len(w), w)))


if __name__ == "__main__":
    for j in (1, 2):
        centralizer(j)
