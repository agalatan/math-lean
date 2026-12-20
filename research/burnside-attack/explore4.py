import random
from collections import Counter
from twisted import *
random.seed(5)
rnd=lambda: bytes(random.randrange(5) for _ in range(N))
for k in (1,2):
    cnt=Counter()
    for it in range(3000):
        c=bytearray(rnd()); c[0]=0; c=bytes(c)
        f=gpow((c,k),5)[0]
        cnt[f]+=1
    print('k',k,'distinct fifth powers',len(cnt))
    for f,n in cnt.most_common(40): print(n,[ (i+1,f[i]) for i in range(N) if f[i]])
