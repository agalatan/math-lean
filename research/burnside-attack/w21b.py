import os, tempfile
WORK = os.environ.get('BURNSIDE_ATTACK_BUILD', tempfile.gettempdir())   # where the pickles of this folder's scripts go
import sys, random
from collections import Counter
from twisted import *
random.seed(int(sys.argv[2]) if len(sys.argv)>2 else 1)
ts=[gw('A'*i+'s'+'a'*i) for i in range(5)]
def pw(word):
    r=GONE
    for i,e in word: r=gmul(r,gpow(ts[i%5],e%5))
    return r
import itertools
def coords(x): return (x[1],)+tuple(x[0][j-1] for j in (2,3,4,6))
basis=[coords(t) for t in ts]; table={}
for v in itertools.product(range(5),repeat=5):
    table[tuple(sum(v[i]*basis[i][j] for i in range(5))%5 for j in range(5))]=v
def cls(x): return table[coords(x)]
w=pw([(4,1),(2,2),(0,1),(1,4)])
C=centralizer(w)
r0=[p for p in C if depth(p)==1][0]; deep=[p for p in C if depth(p)>1]
print('class w',cls(w),'class r0',cls((r0,0)))
# find e,j with class(w^j r0^e) a multiple of n_3 = (0,0,1,4,1)
base=None
for j in range(5):
    for e in range(1,5):
        x=gmul(gpow(w,j),(power(r0,e),0))
        if x[1]!=0 and cls(x)[0]==0 and cls(x)[1]==0: base=x; print('base: w^%d r0^%d class'%(j,e),cls(x))
        if base: break
    if base: break
cnt=Counter(); examples={}
for it in range(int(sys.argv[1])):
    z=prod(power(p,random.randrange(5)) for p in deep)
    c=gmul(base,(z,0))
    assert gmul(c,w)==gmul(w,c) and gpow(c,5)==GONE
    P=centralizer(c)
    d1=[p for p in P if depth(p)==1]
    key=(len(P),len(d1),tuple(sorted(cls((p,0)) for p in d1)))
    cnt[key]+=1; examples.setdefault(key,c)
for k,v in sorted(cnt.items()): print(k,v)
import pickle; pickle.dump((examples,w),open(WORK+'/w21_examples.pkl','wb'))
