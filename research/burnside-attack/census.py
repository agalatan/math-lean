"""Order-five elements of Gamma_R above the class of g_2: g_2 * h for random h in gamma_2(U_R).
Distribution of the order of the centralizer in R and of the classes of its generators."""
import sys, random, itertools
from collections import Counter
from twisted import *
from subgroup import closure
random.seed(9)
ts=[gw('A'*i+'s'+'a'*i) for i in range(5)]
def coords(x): return (x[1],)+tuple(x[0][j-1] for j in (2,3,4,6))
g2=gw('aabABABss')
assert gpow(g2,5)==GONE
# gamma_2(U_R): elements of R with coordinates 1,2,3,4,6 equal to zero
idx=[i for i in range(N) if i+1 not in (1,2,3,4,6)]
def rand_h():
    v=bytearray(N)
    for i in idx: v[i]=random.randrange(5)
    return bytes(v)
cnt=Counter(); n5=0; tot=0
for it in range(int(sys.argv[1])):
    y=gmul(g2,(rand_h(),0)); tot+=1
    if gpow(y,5)!=GONE: continue
    n5+=1
    P=centralizer(y)
    cnt[(len(P),tuple(depth(p) for p in P)[:3])]+=1
print('sampled',tot,'of order five',n5)
for k,v in sorted(cnt.items()): print(k,v)
