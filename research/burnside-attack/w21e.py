import os, tempfile
WORK = os.environ.get('BURNSIDE_ATTACK_BUILD', tempfile.gettempdir())   # where the pickles of this folder's scripts go
import pickle, itertools
from twisted import *
ts=[gw('A'*i+'s'+'a'*i) for i in range(5)]
def pw(word):
    r=GONE
    for i,e in word: r=gmul(r,gpow(ts[i%5],e%5))
    return r
ex,w=pickle.load(open(WORK+'/w21_examples.pkl','rb'))
a,b=ev('a'),ev('b')
Z=fix_in(lambda r: conj(r,a)); Z=fix_in(lambda r: conj(r,b),Z); print('|Z(R)| = 5^%d'%len(Z),[depth(z) for z in Z])
ZG=fix_in(SIGMA[1],Z); print('|Z(Gamma_R) n R| = 5^%d'%len(ZG))
c=[v for k,v in ex.items() if k[0]==15][0]
fplus=lambda i:[(i-1,1),(i,4),(i+1,1)]
fminus=lambda i:[(i+1,1),(i,4),(i-1,1)]
P=centralizer(c)
# elements of C(c) outside R with node classes: c^j * p ; test conjugacy of c itself with all node elements u_i^k, f_i^+-^k
for name,f in [('u%d'%i,[(i,1)]) for i in range(5)]+[('f%d+'%i,fplus(i)) for i in range(5)]+[('f%d-'%i,fminus(i)) for i in range(5)]:
    fe=gpow(pw(f),c[1])
    print(name,gamma_conjugate(fe,c) is not None,end='; ')
print()
# the centralizer of c: is it isomorphic-looking to C(u0)?  compare commutator structure sizes
from subgroup import closure
D=closure(P); print('C_R(c) order 5^%d'%D.order_exp())
der=closure([comm(x,y) for x in P for y in P]); print("derived subgroup of C_R(c): 5^%d"%der.order_exp())
Ps=centralizer(S); ders=closure([comm(x,y) for x in Ps for y in Ps]); print("derived subgroup of C_R(s): 5^%d"%ders.order_exp())
Pf=centralizer(pw(fplus(3))); derf=closure([comm(x,y) for x in Pf for y in Pf]); print("derived subgroup of C_R(f3+): 5^%d"%derf.order_exp())
