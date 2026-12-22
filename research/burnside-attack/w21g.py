"""Are the special elements c' of C(w), w the (2,1) element, conjugate to proven elements of order five?
Proven here: the elements of nonzero degree of C(f) for f a node element (rule C).  Sample the elements of
C(f) whose class is a multiple of n_3, for f in {u3, f1+, f1-, f0+, f0-} (the nodes whose classes commute with n_3),
keep those with a centralizer of order 5^15, and test conjugacy with special c'."""
import sys, random, itertools
from collections import Counter
import twisted
from twisted import *
random.seed(5)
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
fplus=lambda i:[(i-1,1),(i,4),(i+1,1)]
fminus=lambda i:[(i+1,1),(i,4),(i-1,1)]
w=pw([(4,1),(2,2),(0,1),(1,4)])
C=centralizer(w); r0=[p for p in C if depth(p)==1][0]; deep=[p for p in C if depth(p)>1]
base=gmul(w,(power(r0,3),0)); assert cls(base)==(0,0,3,2,3)
special=[]
while len(special)<int(sys.argv[1]):
    z=prod(power(p,random.randrange(5)) for p in deep)
    c=gmul(base,(z,0))
    if len(centralizer(c))==15: special.append(c)
print('special c\':',len(special),'degree',special[0][1])
# conjugacy among the special ones
print('special ones pairwise conjugate to the first:',sum(gamma_conjugate(special[0],c) is not None for c in special[1:]),'of',len(special)-1)
target_cls=cls(special[0]); deg=special[0][1]
for name,f in [('u3',[(3,1)]),('f1+',fplus(1)),('f1-',fminus(1)),('f0+',fplus(0)),('f0-',fminus(0))]:
    fe=pw(f); P=centralizer(fe)
    # elements of C(f) outside R: fe^j * (product of P); want class == target_cls
    cnt=Counter(); hits=0; tried=0
    for it in range(int(sys.argv[2])):
        y=gmul(gpow(fe,random.randrange(5)),(prod(power(p,random.randrange(5)) for p in P),0))
        if y[1]!=deg or cls(y)!=target_cls: continue
        tried+=1
        n=len(centralizer(y)); cnt[n]+=1
        if n==15:
            for c in special[:3]:
                if gamma_conjugate(y,c) is not None: hits+=1
    print(name,'sampled with the class of c\':',tried,'centralizer orders',sorted(cnt.items()),'conjugate to a special c\':',hits,flush=True)
