#!/usr/bin/env python3
"""Check all finite inequalities in Tagged.md with integer arithmetic."""
from collections import defaultdict
from contextlib import redirect_stdout
from fractions import Fraction
from functools import lru_cache
from io import StringIO
from itertools import product, combinations, combinations_with_replacement
from pathlib import Path
from runpy import run_path
import sys

if not __debug__:
    raise RuntimeError("Assertions required")
if len(sys.argv)>2 and sys.argv[2] in ("--words","--axes"):
    sys.stdout=StringIO()
root = Path(sys.argv[1])
home = Path(__file__).resolve().parent
cover = run_path(str(root/'research/burnside-5/code/shear/adian-cover.py'))
ed, nv, ts = cover['incidence'](cover['fold'](cover['words']()))
edges = sorted(ed)
assert (len(edges),nv,cover['girth'](ts),cover['max_overlap'](edges,ts)) == (100,96,30,20)
data = (home/'Angles.txt').read_text().splitlines()
K = int(data[0])
assert K == 64000
W = dict(zip(edges,map(int,data[1].split()),strict=True))

def low(d):
    h = dict.fromkeys(ts,0)
    for _ in range(500):
        r = {(i,t):min(0,W[i]-d+min([0]+[h[j,1-t] for j in turns.values()]))
             for (i,t),turns in ts.items()}
        if r==h:
            return min(h.values())
        h=r
    raise AssertionError('no potential')

@lru_cache(None)
def both(i,j,t):
    assert i != j
    a,b = ts[i,t],ts[j,t]
    return W[i]+W[j]+max([0]+[both(a[d],b[d],1-t) for d in a.keys() & b.keys()])

high = max(both(i,j,t) for i,j in combinations(edges,2) for t in (0,1))
assert high <= 20*K and low(0)>-11*K
print("core, scale",K,"open lower",low(0),"adjusted potential min",low(2*K//5),"CC sum",high)

def rev(p):
    return tuple(5-p[-k] for k in range(len(p)))

def canon(w):
    # Compare rotations by even places, preserving the first color.
    return min(a[j:]+a[:j] for a in (w,rev(w)) for j in range(0,len(w),2))

R = range(1,5)
periods = sorted({canon(p) for m in (2,4) for p in product(R,repeat=m)
                  if m==2 or p[:2]!=p[2:]})
assert len(periods)==68
background = {(p if len(p)==4 else p+p) for p in periods}
assert len(background)==68
phases = [(p[j:]+p[:j]) for w in periods for p in (w,rev(w)) for j in range(0,len(p),2)]
assert len(set(phases))==len(phases)==256
print("short periods",len(periods),"oriented phases at first color",len(phases))

# Use a superset consisting of every 4-periodic background with one
# arbitrary changed turn, in either orientation and any phase.
def pc(i,t,p,rem,charge=0,n=0):
    assert n < 100
    charge += W[i]+1
    best, longest = charge,n+1
    for d,k in ts[i,t].items():
        if rem or d==p[0]:
            a,b = pc(k,1-t,p[1:]+p[:1],rem-int(d!=p[0]),charge,n+1)
            best,longest = max(best,a),max(longest,b)
    return best,longest

cmax,csize = map(max,zip(*(pc(i,t,p,1) for i,t in ts for p in product(R,repeat=4))))
assert cmax<=20*K
print("PC maximum",cmax,"/",K,"max edges",csize)

def cyclic(w):
    chain=[]
    def consume(c,k):
        if chain and chain[-1][0]==c:
            k+=chain.pop()[1]
        if k%5:chain.append((c,k%5))
    for a in w:
        assert a in 'abAB'
        consume(a.lower(),1 if a.islower() else -1)
    while len(chain)>1 and chain[0][0]==chain[-1][0]:
        consume(*chain.pop(0))
    if len(chain)<2:return ()
    if chain[0][0]=='b':chain.append(chain.pop(0))
    assert all(c=="ab"[j%2] for j,(c,k) in enumerate(chain))
    return tuple(v for c,v in chain)



with redirect_stdout(StringIO()):
    source = run_path(str(home/'Cases.py'))['C']
words = {k:v for k,v in source.items() if k not in ('U','V','W','Z') and not k.startswith('power_')}
assert len(words)==181 and len(cyclic(words['g34x']))==9248
words.update({
    'E+':'aabAABaabABAbaBabABAbaaBAAbaaBAbABabaBAbAB',
    'E-':'aabaBAbABabaBAbAABAAbAABAbaBabABAbaBaabaaB',
    'extra0':'abaaBabaBaabaaBaabaBabaaBabABAAbABAbAABAAbAABAbABAAbAB',
    'extra1':'abbabaabbaababbabaababbaabbabaabABBABAABBAABABBABAABABBAABBABAAB',
    'extra2':'abAABBababABBABBaBBabAbABBaabABABBabbabAbbABBaB',
    'extra3':'abaaBaabaBAAbaBaabaaBabaaBAbABAbaaBAbABAbaaB',
    'extra4':'aabababbaababbabaababbaabbababaabbaabbababaabbaababbabaababb',
    'extra5':'babaababbabaababbaabbabaabbabaabbaabbaabbabaabbabaabbaababbabaababbaba',
    'extra6':'AbaBAAbaBAbaBAAbaBAbABAbAABaabaaBaabAABAbAB',
    'extra7':'abaBabaaBAAbAABAAbaaBabaBabABaabABabABaabAB',
    'new70':'AABAbaBAbaBabABabaBabABabABAAbAABAbaaBAbaBabaBAbaBaabaBabAABabABAbaBAb',
    'F2':'aBabABAAbAABAAbABabaBAbABabaaBaabaaBabABAb',
    'F50':'AABaabABAbaaBAbaBAbABaabABAbaBabAABabaBAbaBAAbaBab',
})
if len(sys.argv)>2 and sys.argv[2]=="--words":
    import json
    print(json.dumps(words),file=sys.__stdout__)
    sys.exit(0)

def inv(w):
    return w[::-1].swapcase()
p,q = 'aBAb','BAba'
f = p+q+inv(p)+inv(q)
g = inv(p)+f+p
assert canon(cyclic(inv(f)+inv(g)+f+g)) == canon(cyclic(words['F50']))
assert words['J2'] == 'aabABABaBBabAbABababABBABaBabAABabbabAbbAB'
assert len(words['new70'])==70 and len(words['F50'])==50
names = defaultdict(list)
for key,w in words.items():
    u = cyclic(w)
    assert len(u)>=36 and len(u)%2==0
    names[canon(u) if len(u)<1000 else u].append(key)
assert len(names)==163 and names[canon(cyclic(words['J1']))]==['J1']
assert names[canon(cyclic(words['J2']))]==['J2']
print("inputs", len(words), "axes",len(names),"fifth-power axes",len(names)-1)
print("F2 shares an axis with",names[canon(cyclic(words['F2']))])
assert all(sum(cyclic(words['J1'])[t::2])%5==0 for t in (0,1))
def price(w):
    return Fraction(60 if names[w]==['J1'] else 12, len(w))

# Count internal turns that can match a 4-periodic background with a
# single fault. For each of the four positions choose its modal value.
def pt(w):
    best = 0
    s = w+w
    for i in range(len(w)):
        ds = [[0]*5 for _ in range(4)]
        val = [0]*4
        for j in range(len(w)):
            d = s[i+j]
            t = j%4
            ds[t][d] += 1
            val[t] = max(val[t],ds[t][d])
            if j+1-sum(val)>1:
                break
        else:
            raise AssertionError(w)
        best = max(best,j+1)
    return best
ptlist = [(pt(w),price(w),names[w][0]) for w in names]
ptmax = max((n*(p+Fraction(1,K)),label,n) for n,p,label in ptlist)
assert ptmax[0]<=20 and max(n for n,_,_ in ptlist)<100
print("PT maximum",*ptmax,"max edges",max(n for n,_,_ in ptlist))

def ct(w):
    a,b = price(w).as_integer_ratio()
    best,size = 0,0
    for u in (w,rev(w)):
        for j in range(len(u)):
            for i in edges:
                # The first internal turn of the arc occurs at color j%2.
                t = j%2
                cost = 0
                for n in range(1,1000):
                    cost += W[i]*b + a*K
                    best = max(best,cost)
                    size = max(size,n)
                    d = u[(j+n-1)%len(u)]
                    if d not in ts[i,t]:
                        break
                    i = ts[i,t][d]
                    t = 1-t
                else:
                    raise AssertionError('unbounded CT')
    return Fraction(best,K*b),size,names[w][0]

ctlist = [ct(w) for w in names]
assert max(ctlist)[0] <= 20
print("CT maximum",*max(ctlist),"max edges",max(n for _,n,_ in ctlist))

# Periodic-substring ranks. For 2^k turns, rank the ordered pair of
# 2^(k-1)-turn ranks. For arbitrary length use overlapping end blocks.
classes = defaultdict(list)
levels = [[]]
nxt = []
for w in names:
    for u in (w,rev(w)):
        off = len(nxt)
        for j,d in enumerate(u):
            classes[price(w)].append(off+j)
            levels[0].append((j%2,d))
            nxt.append(off+(j+1)%len(u))
jump = [nxt]

def signature(i,n):
    assert n>=1
    k = n.bit_length()-1
    while k>=len(levels):
        v,j = levels[-1],jump[-1]
        ids = {}
        def encode(t):
            return ids.setdefault(t,len(ids))
        levels.append([encode((a,v[b])) for a,b in zip(v,j)])
        jump.append([j[b] for b in j])
    r = n-(1<<k)
    b = i
    while r:
        m = r.bit_length()-1
        b = jump[m][b]
        r -= 1<<m
    return levels[k][i],levels[k][b]

def distinct(p,q,n):
    a = {signature(i,n) for i in classes[p]}
    if p==q:
        return len(a)==len(classes[p])
    return all(signature(i,n) not in a for i in classes[q])

def longest(p,q):
    # First forbidden edge count is floor(20/(p+q))+1.
    # This many edges have exactly floor(20/(p+q)) internal turns.
    lo,hi = 0,20//(p+q)
    assert distinct(p,q,hi), ("TT",p,q,hi)
    while hi>lo+1:
        mid = (hi+lo)//2
        if distinct(p,q,mid):
            hi = mid
        else:
            lo = mid
    return hi*(p+q),hi,p,q

tt = [longest(p,q) for p,q in combinations_with_replacement(sorted(classes),2)]
print("TT readings",len(nxt),"maximum charge, edges and prices",*max(tt))
print("HWW self comparison",*tt[0])
assert max(tt)[0]<=20
print("All finite overlap checks passed.")


# Two spellings per ordinary criterion. The equivalence in the ordinary
# group uses a Nielsen change and a reduction by fifth powers.
import csv
rows = list(csv.DictReader((root/'research/burnside-infinity/shlepkin/Shlepkin-89.csv').open()))
ids = {r["catalogue_id"] for r in rows if r["lean_finiteness_criterion"].strip()}
assert len(ids)==30
strong = {prefix+i for prefix in ('signed_relator_', 'changed_generators_relator_') for i in ids}
print("30 strong rows, distinct signed or changed axes",sum(bool(strong.intersection(v)) for v in names.values()))
strong.update(['F2','new70','F50'])
guaranteed = [u for u,v in names.items() if strong.intersection(v)]
assert len(strong)==63 and strong<=words.keys()
print("strong axes including F2, new70 and F50",len(guaranteed))
print("cup product rank bound if infinite",125+162-len(guaranteed))
print("strong IDs",','.join(sorted(ids,key=int)))


assert len(guaranteed)==55
# Confirm the only one-tour relator in the free group itself.
roots = (root/'research/burnside-widths/data/J1.txt').read_text().split()
stack = []
for r in roots:
    for c in r*5:
        if stack and stack[-1]==c.swapcase():
            stack.pop()
        else:
            stack.append(c)
assert len(roots)==23 and ''.join(stack)==words['J1']
print('J1 replayed from 23 literal fifth powers')
# Verify the column change in D and the 70-letter transcription.
def normal(w):
    result = []
    for c in w:
        g,v = c.lower(), (1 if c.islower() else -1)
        if result and result[-1][0]==g:
            v += result.pop()[1]
        if v%5:
            result.append((g,v%5))
    return result
for row in rows:
    a = row['signed_relator']
    assert a==row['left_ab']+inv(row['right_ab'])
    assert normal(''.join({'a':'aB','A':'bA','b':'b','B':'B'}[c] for c in a)) == normal(row['changed_generators_relator'])
assert words['new70'] in (root/'research/burnside-5/notes/DIRECTNORMS.md').read_text()
print("All 89 Nielsen changes and S149 spelling verified")


if len(sys.argv)>2 and sys.argv[2]=="--axes":
    print("index\tlabel\ttours\tsyllables\tcriterion\tspellings",file=sys.__stdout__)
    for i,(w,labels) in enumerate(names.items()):
        print(i,labels[0],1 if labels==['J1'] else 5,len(w),int(w in guaranteed),
              ','.join(labels),sep='\t',file=sys.__stdout__)
