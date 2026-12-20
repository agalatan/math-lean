"""Small coefficient check for Optimal.md. Plain Python, no imports from other files."""
from collections import Counter
if not __debug__: raise RuntimeError("Enable assertions")
def inverse(s):
    return s[::-1].swapcase()
def comm(s,t):
    return inverse(s)+inverse(t)+s+t
def coefficient(word,target):
    # State j is the coefficient of prefix target[:j].
    a=[1]+[0]*len(target)
    for letter in word:
        # Positive letters multiply by 1+X; inverse letters solve b(1+X)=a.
        for j in (range(len(target),0,-1) if letter.islower() else range(1,len(target)+1)):
            if target[j-1]==letter.upper():
                a[j]+=a[j-1] if letter.islower() else -a[j-1]
    return a[-1]
s,t='AUUAAA','AAAUUA'
assert Counter(s)==Counter(t)
assert Counter(zip(s,s[1:]))==Counter(zip(t,t[1:]))
w=comm('a',comm(comm(comm('u','a'),'a'),'a'))
assert (coefficient(w,s),coefficient(w,t))==(-3,-1)
p='B'
z=1
for x in 'ABBABABB':
    assert p+x!=x+p
    if p+x<x+p:
        p=p+x
    else:
        p=x+p
        z=-z
assert p=='AAABBBBBB' and z in (1,-1)
print('coefficient pair',coefficient(w,s),coefficient(w,t))
print('first u term',p,z)
