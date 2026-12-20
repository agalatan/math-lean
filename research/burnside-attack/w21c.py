import os, tempfile
WORK = os.environ.get('BURNSIDE_ATTACK_BUILD', tempfile.gettempdir())   # where the pickles of this folder's scripts go
import pickle, itertools
from twisted import *
ts=[gw('A'*i+'s'+'a'*i) for i in range(5)]
def pw(word):
    r=GONE
    for i,e in word: r=gmul(r,gpow(ts[i%5],e%5))
    return r
def coords(x): return (x[1],)+tuple(x[0][j-1] for j in (2,3,4,6))
basis=[coords(t) for t in ts]; table={}
for v in itertools.product(range(5),repeat=5):
    table[tuple(sum(v[i]*basis[i][j] for i in range(5))%5 for j in range(5))]=v
def cls(x): return table[coords(x)]
ex,w=pickle.load(open(WORK+'/w21_examples.pkl','rb'))
fplus=lambda i:[(i-1,1),(i,4),(i+1,1)]
fminus=lambda i:[(i+1,1),(i,4),(i-1,1)]
for key,c in ex.items():
    P=centralizer(c)
    print(key[:2],'depths',[depth(p) for p in P],'classes of generators of depth<=4:',[cls((p,0)) for p in P if depth(p)<=4])
    for name,f in [('u0',[(0,1)]),('f3+',fplus(3)),('f3-',fminus(3))]:
        for k in range(1,5):
            fe=gpow(pw(f),k)
            if fe[1]==c[1]:
                r=gamma_conjugate(fe,c)
                print('   conjugate to',name,'^',k,':',r is not None)
