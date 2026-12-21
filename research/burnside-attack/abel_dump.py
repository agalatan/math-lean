"""Write the coset data of abel.py for abel_mod.cpp:  the relation rows of Y^ab (Y the kernel of G_L -> R/gamma_{c+1})
as sparse integer vectors.   usage: abel_dump.py <L> <c> <output file>"""
import sys, itertools
import pgroup
L, c, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
keep = [i for i in range(pgroup.N) if pgroup.WT[i] <= c]
G = {ch: pgroup.ev(ch) for ch in 'abAB'}
def trunc(e): return bytes(e[i] if pgroup.WT[i] <= c else 0 for i in range(pgroup.N))
one = trunc(pgroup.ONE)
num = {one: 0}; elems = [one]; tree = set(); step = []
for e in elems:
    row = {}
    for ch in 'abAB':
        f = trunc(pgroup.mul(e, G[ch]))
        if f not in num:
            if ch in 'ab':
                num[f] = len(elems); elems.append(f); tree.add((num[e], ch))
        row[ch] = f
    step.append(row)
# vertices only reached through inverses do not occur: the group is finite, a and b generate it as a monoid
step = [{ch: num[r[ch]] for ch in 'abAB'} for r in step]
idx = {}
for v in range(len(elems)):
    for ch in 'ab':
        if (v, ch) not in tree:
            idx[(v, ch)] = len(idx)
def red(w):
    s = []
    for ch in w:
        if s and s[-1] == ch.swapcase(): s.pop()
        else: s.append(ch)
    return ''.join(s)
def canon(w):
    cs = [w[i:] + w[:i] for i in range(len(w))]; wi = w[::-1].swapcase()
    return min(cs + [wi[i:] + wi[:i] for i in range(len(w))])
roots = set()
for ln in range(1, L + 1):
    for t in itertools.product('abAB', repeat=ln):
        w = ''.join(t)
        if red(w) == w and (ln == 1 or w[0] != w[-1].swapcase()):
            roots.add(canon(w))
seen = set(); nrows = 0
with open(out, 'w') as f:
    f.write('%d\n' % len(idx))
    for k in sorted(roots, key=len):
        for v0 in range(len(elems)):
            v = {}; g = v0
            for ch in k * 5:
                if ch in 'ab':
                    e, s, g2 = (g, ch), 1, step[g][ch]
                else:
                    g2 = step[g][ch]; e, s = (g2, ch.lower()), -1
                if e in idx:
                    v[idx[e]] = v.get(idx[e], 0) + s
                g = g2
            assert g == v0
            t = tuple(sorted((i, x) for i, x in v.items() if x))
            if t and t not in seen:
                seen.add(t); nrows += 1
                f.write(' '.join('%d:%d' % p for p in t) + '\n')
print('index', len(elems), 'columns', len(idx), 'rows', nrows)
