import random
from collections import Counter
from twisted import *
random.seed(11)
print('DEF',DEF)
rnd=lambda: bytes(random.randrange(5) for _ in range(N))
def pi(c,k=1): return gpow((c,k),5)[0]
def trunc(f,c): return tuple(f[i] for i in range(N) if WT[i]<=c)
# which coordinates of c influence the fifth power modulo gamma_{d+1}?
for d in (8,9,10,11,12):
    infl=Counter()
    for it in range(60):
        c=bytearray(rnd()); c[0]=0
        base=trunc(pi(bytes(c)),d)
        for i in range(1,N):
            c2=bytearray(c); c2[i]=(c2[i]+1+random.randrange(4))%5
            if trunc(pi(bytes(c2)),d)!=base: infl[i+1]+=1
    print('mod gamma_%d: influential generators'%(d+1),sorted(infl.items()))
