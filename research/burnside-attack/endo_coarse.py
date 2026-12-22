"""Coarse test of the endomorphism rule.

Rule (valid in the shear extension G~ = <a, s>): if a' is in B, s'^5 = 1 and s' commutes with a'^-1 s' a', then
a -> a', s -> s' is an endomorphism psi of G~, so psi(w)^5 = 1 whenever w^5 = 1.
On classes (U^ab = F_5[t]/(t^5-1), u_i -> t^i): if a' = a^j n with n in N then psi_*(v) = v(t^j) * xi', xi' = class(s').
Necessary for the hypothesis: delta(xi', t^j xi') = 0.
Question: starting from classes that have proven lifts of order five, can psi_* reach an exceptional line?
"""
import itertools
def L(v): return sum(v)%5
def C(v): return sum(v[i]*v[(i+1)%5]*v[(i+3)%5] for i in range(5))%5
def delta0(x,y):
    D=[(x[i]*y[(i+2)%5]-x[(i+2)%5]*y[i])%5 for i in range(5)]
    return len(set(D))==1
def mulA(x,y):
    r=[0]*5
    for i in range(5):
        for j in range(5): r[(i+j)%5]=(r[(i+j)%5]+x[i]*y[j])%5
    return tuple(r)
def dil(v,j): 
    r=[0]*5
    for i in range(5): r[(i*j)%5]=(r[(i*j)%5]+v[i])%5
    return tuple(r)
def shift(v,j): return tuple(v[(i-j)%5] for i in range(5))
E=[tuple(int(i==k) for i in range(5)) for k in range(5)]
nodes=set()
for i in range(5):
    n=[0]*5; n[(i-1)%5]=1; n[i]=4; n[(i+1)%5]=1
    for k in range(1,5):
        nodes.add(tuple((k*x)%5 for x in E[i])); nodes.add(tuple((k*x)%5 for x in n))
allv=[v for v in itertools.product(range(5),repeat=5) if L(v)]
cubic=[v for v in allv if C(v)==0]
proven=set(v for v in cubic if any(delta0(v,n) for n in nodes))
excl=set(cubic)-proven
print('cubic',len(cubic),'proven classes',len(proven),'exceptional',len(excl))
reach=set(proven); rounds=0
while True:
    rounds+=1; new=set()
    for xi in reach:
        for j in range(1,5):
            if not delta0(xi,shift(xi,j)): continue
            for v in reach:
                w=mulA(dil(v,j),xi)
                if L(w) and w not in reach: new.add(w)
    print('round',rounds,'new classes',len(new),'of which on the cubic',len([w for w in new if C(w)==0]),'exceptional',len(new&excl))
    if not new: break
    bad=[w for w in new if C(w)!=0]
    if bad: print('  a class off the cubic would be reached, e.g.',bad[0],'(so the coarse hypothesis is not sufficient)')
    reach|=set(w for w in new if C(w)==0)
    if rounds>5: break
print('reached exceptional classes:',len(reach&excl))
# which (xi, j) pairs satisfy the hypothesis coarsely?
pairs=[(xi,j) for xi in proven for j in range(1,5) if delta0(xi,shift(xi,j))]
print('pairs (xi, j) with delta(xi, t^j xi) = 0:',len(pairs),' normalized xi:',sorted(set(tuple((pow(L(x),-1,5)*c)%5 for c in x) for x,j in pairs))[:40])
