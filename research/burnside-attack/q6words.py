"""The words of length 7 whose fifth power is not 1 in the largest finite 5-quotient of G_6 (order 5^35).
Input: the output of  pq hww.txt 6 2 plain report=7 .  The fifth power is z^e, z the generator beyond R.
What do the 560 words have in common?  Tabulate e against the exponent sums (x, y) mod 5 of the word."""
import sys, re
from collections import Counter, defaultdict
import itertools
rows = {}
for l in open(sys.argv[1]):
    m = re.match(r'\s+([abAB]+)\^5 =((?: 35)+)\s*$', l)
    if m:
        rows[m.group(1)] = len(m.group(2).split())
def red(w):
    s = []
    for ch in w:
        if s and s[-1] == ch.swapcase(): s.pop()
        else: s.append(ch)
    return ''.join(s)
allw = [w for w in (''.join(t) for t in itertools.product('abAB', repeat=7)) if red(w) == w and w[0] != w[-1].swapcase()]
print('cyclically reduced words of length 7:', len(allw), ' with nontrivial fifth power:', len(rows))
def ab(w): return ((w.count('a') - w.count('A')) % 5, (w.count('b') - w.count('B')) % 5)
tab = defaultdict(Counter)
for w in allw:
    tab[ab(w)][rows.get(w, 0)] += 1
print('exponent sums (x, y) mod 5 -> distribution of e (0 = fifth power trivial):')
for k in sorted(tab):
    print('  ', k, dict(sorted(tab[k].items())))
# invariance: rotation, inversion
bad = 0
for w, e in rows.items():
    for i in range(1, 7):
        if rows.get(w[i:] + w[:i], 0) != e: bad += 1
    if rows.get(w[::-1].swapcase(), 0) != (5 - e) % 5: bad += 1
print('violations of invariance under rotation and of e(w^-1) = -e(w):', bad)
cyc = set(min(w[i:] + w[:i] for i in range(7)) for w in rows)
print('cyclic classes:', len(cyc))
syl = Counter()
for w in cyc:
    # syllable type: the cyclic sequence of exponents
    s = re.findall(r'a+|A+|b+|B+', w + w)
    syl[tuple(sorted(Counter(len(x) for x in re.findall(r'a+|A+|b+|B+', w)).items()))] += 1
print('by multiset of syllable lengths:', dict(syl))
print('examples:', sorted(cyc)[:12])
