"""All elements w s^k (w a reduced word of length <= n in a, b with a-exponent sum 0 mod 5, k = 1..4) of Gamma_R
whose class lies on an exceptional line and whose fifth power is 1 in R.  For each: the centralizer order
(5^9 'poor' or 5^10 'rich'), and the fifth power as a cyclic word.  Output: one line per distinct cyclic word:
  length  word  point  k  w  centralizer-exponent
"""
import sys, itertools
from twisted import *
import words5
n=int(sys.argv[1])
ts=[gw('A'*i+'s'+'a'*i) for i in range(5)]
def coords(x): return (x[1],)+tuple(x[0][j-1] for j in (2,3,4,6))
basis=[coords(t) for t in ts]; table={}
for v in itertools.product(range(5),repeat=5):
    table[tuple(sum(v[i]*basis[i][j] for i in range(5))%5 for j in range(5))]=v
ROWS=["40214 41303 42442 43031 44120","04412 14303 24244 34130 44021","03413 14402 20441 31430 42424","03143 12044 21440 30341 44242","02144 13034 24424 30314 41204"]
line={}
for row in ROWS:
    for p in row.split():
        v=tuple(int(c) for c in p)
        for k in range(1,5): line[tuple((k*x)%5 for x in v)]=p
seen={}
letters={'a':ev('a'),'b':ev('b'),'A':ev('A'),'B':ev('B')}
def walk(w,e,alpha):
    if w and alpha%5==0:
        for k in range(1,5):
            x=(e,k); c=table[coords(x)]
            if c in line and gpow(x,5)==GONE:
                f=words5.spow((w,k),5); fw=words5.cyc(f[0]); cw=words5.canon(fw)
                if cw not in seen:
                    seen[cw]=(line[c],k,w,len(centralizer(x)))
    if len(w)==n: return
    for ch in 'abAB':
        if w and w[-1]==ch.swapcase(): continue
        walk(w+ch,mul(e,letters[ch]),alpha+(ch=='a')-(ch=='A'))
walk('',ONE,0)
for cw,(p,k,w,ce) in sorted(seen.items(),key=lambda t:(len(t[0]),t[0])):
    print(len(cw),cw,p,k,w,ce)
