"""For the short words on line 0 whose centralizer in R leaves gamma_2: the classes of the centralizer."""
import os, tempfile
WORK = os.environ.get('BURNSIDE_ATTACK_BUILD', tempfile.gettempdir())   # where the pickles of this folder's scripts go
import pickle, sys
from collections import Counter
from twisted import *
ts=[gw('A'*i+'s'+'a'*i) for i in range(5)]
# class of (c,k): solve from coordinates (k; e2,e3,e4,e6) using the classes of u_i
import itertools
def coords(x): return (x[1],)+tuple(x[0][j-1] for j in (2,3,4,6))
basis=[coords(t) for t in ts]
table={}
for v in itertools.product(range(5),repeat=5):
    table[tuple(sum(v[i]*basis[i][j] for i in range(5))%5 for j in range(5))]=v
def cls(x):
    assert x[0][0]==0
    return table[coords(x)]
def normalized(v):
    L=sum(v)%5
    if L==0: return None
    k=pow(L,-1,5); return ''.join(str((k*x)%5) for x in v)
found=pickle.load(open(WORK+'/line0_%s.pkl'%sys.argv[1],'rb'))
cnt=Counter(); ex={}
for el,(w,p) in found.items():
    assert normalized(cls(el))==p
    P=centralizer(el)
    out=set()
    for q in P:
        if depth(q)==1:
            for j in range(5):
                z=gmul(gpow(el,j),(q,0))
                if z[1]!=0:
                    out.add(normalized(cls(z)))
    if out:
        key=(p,tuple(sorted(out))); cnt[key]+=1; ex.setdefault(key,(w,len(P)))
for k,v in sorted(cnt.items()): print(k,v,'example',ex[k])
