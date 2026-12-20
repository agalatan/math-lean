"""No universal class-22 repair on replacing x28 by [z,b], z independent."""
from itertools import combinations
from collections import Counter
if not __debug__: raise RuntimeError("Enable assertions")
D={'BAAZZAAB':1,'BAAZAABZ':4,'BAAAZZAB':4,'BAAAZABZ':1,
   'AAZZAABB':2,'AAZBZAAB':2,'AAZAABZB':3,'AAZAABBZ':3,
   'AABZZAAB':2,'AABZAABZ':3,'AAAZZABB':3,'AAAZBZAB':3,
   'AAAZABZB':2,'AAAZABBZ':2,'AAABZZAB':3,'AAABZABZ':2}
assert all(sorted(s)==list("AAAABBZZ") for s in D)
allcuts=Counter()
for w,d in D.items():
    for cuts in combinations(range(1,8),4):
        parts=tuple(sorted(w[i:j] for i,j in zip((0,)+cuts,cuts+(8,))))
        allcuts[parts]+=d
assert sum(allcuts.values())==sum(D.values())*35
assert all(v%5==0 for v in allcuts.values())
def inverse(s):
    return s[::-1].swapcase()
def comm(s,t):
    return inverse(s)+inverse(t)+s+t
def coefficient(word,target):
    a=[1]+[0]*len(target)
    for letter in word:
        for j in (range(len(target),0,-1) if letter.islower() else range(1,len(target)+1)):
            if target[j-1]==letter.upper():
                a[j]+=a[j-1] if letter.islower() else -a[j-1]
    return a[-1]
u=comm('z','b')
target=comm('a',comm(comm(comm(u,'a'),'a'),'a'))
r=sum(d*coefficient(target,w) for w,d in D.items())
assert r%5
print("cuts checked",len(D)*35,"distinct cut types",len(allcuts),"target",r%5)
