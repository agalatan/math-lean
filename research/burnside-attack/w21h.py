"""Exact test: does C(c') contain a conjugate of a power of a node element, for special c' in C(w)?"""
import sys, random, itertools, time
from twisted import *
random.seed(int(sys.argv[2]) if len(sys.argv)>2 else 5)
ts=[gw('A'*i+'s'+'a'*i) for i in range(5)]
def pw(word):
    r=GONE
    for i,e in word: r=gmul(r,gpow(ts[i%5],e%5))
    return r
fplus=lambda i:[(i-1,1),(i,4),(i+1,1)]
fminus=lambda i:[(i+1,1),(i,4),(i-1,1)]
w=pw([(4,1),(2,2),(0,1),(1,4)])
C=centralizer(w); r0=[p for p in C if depth(p)==1][0]; deep=[p for p in C if depth(p)>1]
base=gmul(w,(power(r0,3),0))
# control: the helper C1 of J1 commutes with u1; the search must find a conjugate of u1 in C(C1)
C1=(ev('ABa'),1); P=centralizer(C1)
y,n=find_conjugate_in_coset(ts[1],C1 if False else (ONE,1) if False else gmul(gpow(C1,1),GONE),P)
print('control: a conjugate of u1 in C1*C_R(C1):',y is not None,'branches',n,flush=True)
g1=(ev('aabAAB'),2)
y,n=find_conjugate_in_coset(gpow(ts[1],2),g1,centralizer(g1)); print('control: a conjugate of u1^2 in g1*C_R(g1) (expected none):',y is not None,'branches',n,flush=True)
done=0
while done<int(sys.argv[1]):
    z=prod(power(p,random.randrange(5)) for p in deep)
    c=gmul(base,(z,0)); P=centralizer(c)
    if len(P)!=15: continue
    done+=1
    for name,f in [('u3',[(3,1)]),('f1+',fplus(1)),('f1-',fminus(1)),('f0+',fplus(0)),('f0-',fminus(0)),('f3+',fplus(3)),('f3-',fminus(3))]:
        fe=pw(f)
        for k in (1,):
            for j in range(5):
                b0=gpow(c,j)
                if b0[1]!=fe[1]: continue
                t=time.time(); y,n=find_conjugate_in_coset(fe,b0,P)
                print('special',done,name,'conjugate in c\'^%d C_R(c\'):'%j,y is not None,'branches',n,round(time.time()-t,1),'s',flush=True)
