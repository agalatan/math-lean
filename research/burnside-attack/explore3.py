import random
from collections import Counter
from twisted import *
random.seed(5)
rnd=lambda: bytes(random.randrange(5) for _ in range(N))
cnt=Counter()
for it in range(300):
    c=bytearray(rnd()); c[0]=0; c=bytes(c)       # a-exponent 0: c in N = <<b>>
    k=random.randrange(1,5)
    x=(c,k); f=gpow(x,5)
    cnt[('T',depth(f[0]))]+=1
for it in range(300):
    c=bytearray(rnd()); c[0]=random.randrange(1,5); c=bytes(c)
    k=random.randrange(1,5)
    f=gpow((c,k),5)
    cnt[('nonT',depth(f[0]))]+=1
print(sorted(cnt.items()))
