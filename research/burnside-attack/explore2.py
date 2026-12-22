import random, time, sys
from collections import Counter
from twisted import *
random.seed(3)
for name,w in [('g2','aabABAB'),('g1','aabAAB')]:
    g=(ev(w),2)
    A=centralizer(g)
    ab=all(mul(p,q)==mul(q,p) for p in A for q in A)
    print(name,'A abelian:',ab)
    t=time.time(); cnt=Counter()
    for it in range(40):
        u=prod(power(p,random.randrange(5)) for p in A)
        y=gmul(g,(u,0))
        assert gmul(y,g)==gmul(g,y)
        Py=centralizer(y)
        cnt[tuple(depth(p) for p in Py)]+=1
    print(name,cnt,round((time.time()-t)/40,3),'s each')
