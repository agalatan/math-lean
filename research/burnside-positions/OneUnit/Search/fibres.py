# codex-2f29. 250 pairs left after the marked projection.
import json,sys,itertools
from collections import Counter
from engel import D,sh,inv,red
u=D(D("a"))
t=sh(u)
def pw(w,i):
    i=(i+2)%5-2
    return w*i if i>=0 else inv(w)*(-i)
def word(v):
    i,j,k=v
    return red(pw(u,i)+t+pw(u,j)+t+pw(u,k)+t)
def canon(s):
    if not s:return ''
    def cuts():
        for w in [s,s[::-1]]:
            for i,c in enumerate(w):
                q=sh(w[i:]+w[:i],97-ord(c.lower()))
                yield q if q[0]=='A' else q.swapcase()
    return min(cuts())
files=json.loads(sys.stdin.readlines()[-1])
total=Counter()
cases={}
for group in files:
    for v,z in itertools.combinations(group,2):
        s=canon(red(word(v)+inv(word(z)),True))
        assert s
        cases.setdefault(s,[]).append((v,z))
        total[len(s)]+=1
print('pairs',sum(total.values()),'unique',len(cases),'by length',sorted(total.items()))
assert sum(total.values())==250
for w in sorted(cases,key=lambda s:(len(s),s)):
    print(len(w),w,len(cases[w]),cases[w][0])
