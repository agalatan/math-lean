"""Universal Fox norm obstruction. Run with Python 3 and assertions enabled."""
from Orbit import j1,j2,table,support,product,inv
from collections import Counter
import itertools
from functools import lru_cache
prod=lru_cache(None)(product)
@lru_cache(None)
def inverse(x):
 return prod(prod(x,x),prod(x,x))
@lru_cache(None)
def cycle(x,y):
 assert x!=y
 g=prod(y,inverse(x))
 assert prod(g,x)==y
 z=prod(g,y);t=prod(g,z);r=prod(g,t)
 assert prod(g,r)==x
 return frozenset((x,y,z,t,r))
def dense(s,state=False):
 out=set()
 for c,sgn in itertools.product('ab',(1,-1)):
  keys=set(x for (x,l),v in s.items() if c==l and sgn==v)
  for x,y in itertools.combinations(keys,2):
   O=cycle(x,y)
   if len(O&keys)>=(3 if state else 2):
    out.add((O,c,sgn,len(O&keys)))
 return out
def move(s,O,c,v):
 n=Counter(s)
 for x in O:n[x,c]-=v
 return {k:l for k,l in n.items() if l}
from collections import defaultdict,deque
@lru_cache(None)
def group(O):
 x=next(iter(O))
 return frozenset(prod(y,inverse(x)) for y in O)
@lru_cache(None)
def shift(O,c):
 return frozenset(prod(x,table(c,4)) for x in O)
def allmoves(s,cap):
 base=sum(abs(v) for v in s.values())
 assert 42<=base<=cap
 # Every visible move is constant on one left orbit system, or 5-divisible entrywise.
 assert cap-base<=4 and all(abs(v)==1 for v in s.values())
 by_group=defaultdict(list)
 for O,c,v,k in dense(s):
  by_group[group(O)].append((O,c,v,5-2*k))
 if cap-base>=3:
  # Extra orbits with only one match can appear without dense rows
  # only as one orbit forming a directed cycle.
  for (x,c),v in s.items():
   O=cycle(x,prod(x,table(c,4)))
   if sum(s.get((y,c))==v for y in O)==1:
    yield move(s,O,c,v)
 for group0,actions in by_group.items():
  gain=sum(max(0,-c) for *_,c in actions)
  assert cap-base+gain<=4,(cap,base,gain)
  if cap-base+gain>=3:
   # One orbit with exactly one match, plus a nonempty selection of dense rows.
   for i in range(1,len(actions)+1):
    for base_rows in itertools.combinations(actions,i):
     if sum(row[-1] for row in base_rows)+3>cap-base:continue
     for (x,c),v in s.items():
      O=frozenset(prod(g,x) for g in group0)
      if sum(s.get((y,c))==v for y in O)!=1:continue
      debt=Counter();rows=base_rows+((O,c,v,3),)
      if len(set((P,l) for P,l,*_ in rows))<len(rows):continue
      for P,l,b,cost in rows:
       debt[P]+=b;debt[shift(P,l)]-=b
      if any(debt.values()):continue
      t=s
      for P,l,b,cost in rows:t=move(t,P,l,b)
      yield t
  # The remaining moves use only orbits with at least two matches.
  for i in range(1,len(actions)+1):
   for rows in itertools.combinations(actions,i):
    if len(set((O,c) for O,c,*_ in rows))<i or base+sum(row[-1] for row in rows)>cap:continue
    debt=Counter()
    for O,c,v,cost in rows:
     debt[O]+=v;debt[shift(O,c)]-=v
    if any(debt.values()):continue
    t=s
    for O,c,v,cost in rows:t=move(t,O,c,v)
    yield t
def walk(w,cap):
 s,_=support(w,4)
 q=deque([s]); seen={frozenset(s.items())}
 norms=Counter()
 while q:
  s=q.popleft()
  norms[sum(abs(v) for v in s.values())]+=1
  for t in allmoves(s,cap):
   name=frozenset(t.items())
   if name not in seen:
    seen.add(name);q.append(t)
 print('cap',cap,'nodes',len(seen),'heights',sorted(norms.items()))
for w in (j1,j2):
 for cap in (43,44,45,46):walk(w,cap)
