"""Orbit of the conjugacy class of g_2 (or another element) in Gamma_R under known automorphisms of G~.

Generators: conjugation by s, psi_f (a -> a f, s -> s; f fixed by the shear), and their conjugates by powers of Phi.
All of them act trivially on U^ab up to the rotation that conjugation by a induces.
"""
import sys, time
from twisted import *
from autos import *
start=gw(sys.argv[1]) if len(sys.argv)>1 else gw('aabABABss')
assert gpow(start,5)==GONE
fs=['abA','babA','abAb','abAabA','BabAb','abbA' if False else 'abAAbaaBA']
base=[]
for f in fs:
    try: base.append(psi(f))
    except AssertionError: print('not fixed:',f)
gens=[('s',Endo(ev('a'),S))]   # placeholder for conjugation by s, handled below
autos=list(base)
PH=[power_of(PHI,i) for i in range(4)]; PHinv=[power_of(PHI,(20-i)%20) for i in range(4)]
for i in range(1,4):
    for p in base[:3]:
        autos.append(compose(PH[i],compose(p,PHinv[i])))
print('automorphisms:',len(autos),flush=True)
def conj_s(x): return (SIGMA[1](x[0]),x[1])
c0=canonical(start); seen={c0:0}; queue=[c0]; t=time.time()
sizes={}
while queue:
    x=queue.pop()
    ims=[conj_s(x)]+[f(x) for f in autos]
    for y in ims:
        c=canonical(y)
        if c not in seen:
            seen[c]=1; queue.append(c)
    if len(seen)%50<3: print(len(seen),'classes so far',round(time.time()-t),'s',flush=True)
print('orbit size (R-classes):',len(seen))
from collections import Counter
print('centralizer orders in the orbit:',Counter(len(centralizer(x)) for x in list(seen)[:40]))
