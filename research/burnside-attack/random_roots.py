"""Random cyclically reduced words, for `pq ... probefile=` (section 19 of LOG.md).
usage: random_roots.py <output file> [seed=188]      10,000 words of each of the lengths 20, 30, 40 (or a little less)"""
import random, sys
random.seed(int(sys.argv[2]) if len(sys.argv) > 2 else 188)
out = []
for n in (20, 30, 40):
    for _ in range(10000):
        w = []
        while len(w) < n:
            c = random.choice('abAB')
            if w and w[-1] == c.swapcase():
                continue
            w.append(c)
        while w[0] == w[-1].swapcase():
            w.pop()
        out.append(''.join(w))
open(sys.argv[1], 'w').write('\n'.join(out) + '\n')
