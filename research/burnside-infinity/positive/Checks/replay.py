"""codex-2f29. Check all shortenings, weights and word counts. Python 3.9+."""
from collections import Counter
import csv, json
from fractions import Fraction
from compress import greedy, simplify, inv
from solve import syll
from rules import canon, shear, replace

if not __debug__:
    raise RuntimeError("Enable assertions")
traces = json.load(open("traces.json"))
hard = Counter()
for s, path in traces.items():
    assert path and s and s == canon(s)
    for which, i, m, k in path:
        assert len(s) % 2 == 0 and s
        if which == 'S':
            assert i in (0,1) and 1 <= m <= 4 and 1 <= k <= 4
            s = shear(s,i,m,k)
        else:
            assert which == 'P' and 0 <= i < len(s)
            assert m % 2 == 0 and 2 <= m <= len(s) and 0 <= k <= min(len(s),5*m)
            a = s[i:] + s[:i]
            assert a[:k] == (a[:m]*5)[:k]
            s = replace(s,i,m,k)
        assert len(s)%2 == 0
        s = canon(s)
    assert not s
bad = set()
for line in open('cut.txt'):
    w,v = line.split()
    if v == 'epsilon':
        v = ''
    assert set(w+v) <= set('ab') and 0 <= len(v) < len(w) <= 27
    assert (len(w)-len(v)) % 5 == 0 and w not in bad
    bad.add(w)
    t = greedy(simplify(w+inv(v)))
    if t:
        u = syll(t)
        assert u in traces
        hard[u] += 1
assert set(traces) == set(hard)
print('shortenings',len(bad),'hard',sum(hard.values()),'orbits',len(hard))

# Independent suffix automaton. States are strings, constructed without failure links.
for w in bad:
    assert all(w[i:j] not in bad for i in range(len(w)) for j in range(i+5,len(w)+1)
               if i or j < len(w))
def graph(bad):
    prefix = {w[:i] for w in bad for i in range(len(w))}
    assert bad.isdisjoint(prefix)
    def advance(w):
        while w:
            if w in bad:
                return None
            if w in prefix:
                return w
            w = w[1:]
        return ''
    edges = {s: (advance(s+'a'),advance(s+'b')) for s in prefix}
    return prefix,edges
prefix,edges = graph(bad)
counts = Counter({'':1})
rows = list(csv.DictReader(open('radius.csv')))
assert len(rows) == 27
for n,r in enumerate(rows,1):
    assert n == int(r['length'])
    nxt = Counter()
    for s, m in counts.items():
        for u in edges[s]:
            if u is not None:
                nxt[u] += m
    assert sum(nxt.values()) == int(r['geodesic'])
    assert sum(len(w)==n for w in bad) == int(r['minimal'])
    counts = nxt
print('DP through 27',sum(counts.values()))
bad = {s for s in bad if len(s)<=26}
assert len(bad)==3614 and bad==set(open('seeds.txt').read().split())
prefix, edges = graph(bad)
V = {s:1000000 for s in prefix}
V[None] = 0
# Monotone simultaneous iteration, independent of the Gauss-Seidel C++ order.
for j in range(500):
    old = V.copy()
    for s,(a,b) in edges.items():
        h = min(old[s],100*(old[a]+old[b])//191)
        V[s] = h if h>=400000 else 0
    if V==old:
        break
assert V['']>0 and V[None]==0
for s,(a,b) in edges.items():
    assert not V[s] or 400000 <= V[s] <= 1000000
    assert 191*V[s] <= 100*(V[a]+V[b])
print('states',len(prefix)+len(bad),'active',sum(bool(m) for m in V.values()),
      'root',V[''],'min',min(m for m in V.values() if m))

Z = {s:0 for s in V}
for j in range(500):
    old = Z.copy()
    for s,(a,b) in edges.items():
        if V[s]:
            Z[s] = max(0,870000-V[s]+(25*(old[a]+old[b])+45)//46)
    if Z==old:
        break
assert Z['']==0 and min(Z.values())>=0
for s,(a,b) in edges.items():
    if V[s]:
        assert 46*(V[s]-870000+Z[s]) >= 25*(Z[a]+Z[b])
    else:
        assert Z[s]==0
print("potential maximum",max(Z.values()),"root",Z[''])
r = Fraction(19,23)
a = Fraction(100,87)*r**27/(1-r)
assert a < Fraction(7,184)
print('tail',float(a),'allowance',7/184)
