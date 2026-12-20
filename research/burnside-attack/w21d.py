import os, tempfile
WORK = os.environ.get('BURNSIDE_ATTACK_BUILD', tempfile.gettempdir())   # where the pickles of this folder's scripts go
import pickle, itertools
from twisted import *
from subgroup import closure
ts=[gw('A'*i+'s'+'a'*i) for i in range(5)]
def pw(word):
    r=GONE
    for i,e in word: r=gmul(r,gpow(ts[i%5],e%5))
    return r
ex,w=pickle.load(open(WORK+'/w21_examples.pkl','rb'))
fplus=lambda i:[(i-1,1),(i,4),(i+1,1)]
fminus=lambda i:[(i+1,1),(i,4),(i-1,1)]
z=gen(34)
H=closure([ev('b'),ev('abA')]); print('x34 in <b, aba^-1>:',z in H, ' C_R(s) inside <b,aba^-1,x34>:',all(p in closure([ev('b'),ev('abA'),z]) for p in centralizer(S)))
c=[v for k,v in ex.items() if k[0]==15][0]
for j in range(5):
    cz=(mul(c[0],power(z,j)),c[1])
    for name,f in [('u0',[(0,1)]),('f3+',fplus(3)),('f3-',fminus(3))]:
        fe=gpow(pw(f),c[1])
        r=gamma_conjugate(fe,cz)
        if r: print('c * x34^%d is conjugate to'%j,name,'^%d'%c[1])
