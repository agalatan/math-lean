"""Three fifth powers matching the HWW commutator through class 21.

Use Python 3.10+ without -O. No HWW or external code is used.
The discrepancy first appears at weight 22. This proof works in
the free nilpotent quotient. It does not factor the whole word.
"""
from collections import Counter
if not __debug__: raise RuntimeError("Enable assertions")
def inv(w):
    return w[::-1].swapcase()
def red(w):
    t=[]
    for c in w:
        if t and t[-1]==c.swapcase(): t.pop()
        else: t.append(c)
    return ''.join(t)
def cm(u,v):
    return red(inv(u)+inv(v)+u+v)
def left(s):
    v=s[0]
    for c in s[1:]:v=cm(v,c)
    return v
def conj(i):
    return 'A'*i+'u'+'a'*i
def power(c,n):
    return (c if n>=0 else inv(c))*abs(n)
sigma=[-5, -5, 4, 3, -4, 1, -4, -2, -1, 5, 5]
r=red(''.join(power(conj(abs(i)-1),1 if i>0 else -1) for i in sigma))
# The target [a,x34] is the inverse of [u,a,a,a,a].
roots=[inv(r),'uuA','aUUU']
target=cm('a',left('uaaa'))
prod=red(''.join(c*5 for c in roots))
def substitute(s):
    x28=left('babbababb')
    return red(''.join({'u':x28,'U':inv(x28)}.get(c,c) for c in s))
assert substitute(target)==cm('a',left('babbababbaaa'))
def weight(w):return len(w)+8*w.count('U')
def magnus(s,cap=22):
    out={'':1}
    for c in s:
        letter=c.upper()
        sign=1 if c.islower() else -1
        z=Counter()
        for w,t in out.items():
            n=(cap-weight(w))//weight(letter)
            if sign>0:n=min(n,1)
            for k in range(n+1):z[w+letter*k]+=t*sign**k
        out={w:c for w,c in z.items() if c}
    return Counter(out)
m=magnus(target)
m.subtract(magnus(prod))
delta={w:t for w,t in m.items() if t}
assert min(weight(w) for w in delta)==22
assert all(w.count('U')==2 for w in delta)
# Lexicographically smallest term, A < B, in the ordinary expansion.
# Each leading U-term has shape of length 9. There is no ambiguity
# between U and A after replacing U since U's leading term contains B.
def leading(s):
    w,c=s[0].upper(),1
    for v in s[1:].upper():
        assert w+v!=v+w
        if w+v<v+w:w=w+v
        else:w=v+w;c=-c
    return w,c
u,t=leading('babbababb')
ordinary={w.replace('U',u):t*t*v for w,v in delta.items()}
assert len(ordinary)==len(delta)
print("u = [b,a,b,b,a,b,a,b,b]")
print("weighted target",target)
print("weighted fifth roots in order",roots)
print("signed lengths after substitution",list(map(lambda w:len(substitute(w)),roots)))
print("all differences through weighted degree 21 vanish")
print("weight 22",delta)
print("leading degree-22 mismatch in target minus product",min(ordinary),ordinary[min(ordinary)])
if __name__=='__main__' and __import__('sys').argv[1:]==['--write']:
    with open('ThreeRoots.txt','w') as f:
        for s in roots:print(substitute(s),file=f)
