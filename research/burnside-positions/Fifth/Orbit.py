"""Finite fifth-power support check in C5*C5. Uppercase letters mean inverses."""
from itertools import groupby

def inv(w):
    return w[::-1].swapcase()

def power(w,i):
    return w*i if i>=0 else inv(w)*(-i)

def reduce(w):
    stack=[]
    for c in w:
        x=1 if c.islower() else -1
        if stack and stack[-1][0]==c.lower():
            x+=stack.pop()[1]
        x=(x+2)%5-2
        if x:
            stack.append((c.lower(),x))
    return ''.join(power(c,x) for c,x in stack)

def syllables(w):
    return tuple(''.join(ls) for _,ls in groupby(w,key=str.lower))

def rotations(w):
    return [w[i:]+w[:i] for i in range(len(w))]

def canon(w):
    w=reduce(w)
    while len(w)>1 and w[0].lower()==w[-1].lower():
        runs=syllables(w)
        if len(runs)==1:
            break
        w=reduce(''.join(runs[1:]+runs[:1]))
    runs=syllables(w)
    if len(runs)<=1:return ''
    return min(''.join(z) for z in rotations(runs)+rotations(syllables(inv(w)))) if runs else ''

x='AA';t='AABB'
def S(i,j):return power(power(t,i)+x,j)+t
def proof():
    for i in range(-2,3):
        z=power(t,i)+x
        p=z*2
        for j in range(-3,2):
            s=S(i,j)
            yield (s*2+p,inv(s),3)
            yield (s,p+s*2+p,3)
            yield (s,p+inv(s)*2+p,2)
        for j in [-3,-2]:
            s=S(i,j)
            for k in range(5):
                b=[z*5+s if l<k else s for l in range(5)]
                b[2]+=inv(p)
                b[4]+=inv(p)
                v=''.join(b[k:]+b[:k])
                yield z,v,5
    for i,d,j in [(1,2,-2),(2,2,-2),(2,1,-3)]:
        a=i+d-5
        z=power(t,a)+x
        for k in range(-2*j-2):
            # go from z' = t^5 z to z, negative factors
            b=[inv(z)+(inv(t)*5 if l<k else '') for l in range(-2*j-2)]
            b[-j-3]+=t
            b[-1]+=t
            v=''.join(b[k+1:]+b[:k+1])
            if k in (-j-3,len(b)-1):v=t+v[:-len(t)]
            yield inv(t),v,5

def supplements():
    for i in range(-2,3):
        z=power(t,i)+x
        yield z,S(i,-3),5
    w=inv(x)+power(t,-2)
    yield t,w,5
    yield t,w+inv(power(t,-2)+x),5
    yield t,power(t,-2)+x,5
    yield t,power(t,-2)+x+power(t,2)+x,5
    yield from [('AABB', 'bbaabbaabbaabbaaaBB', 5),
                ('BBa', 'AbbAbbAAA', 5),
                ('AABB', 'bbaabbaabbaaaBBAABBaBB', 5),
                ('AABB', 'bbaabbaabbbbaabb', 5),
                ('AAb', 'BaaBaaBBB', 5),
                ('BBA', 'abbabbabbaAA', 5),
                ('bbA', 'aBBaBBaBBaAA', 5),
                ('AAb', 'BaaBaaBaaBbb', 5),
                ('AABB', 'bbaabbaaaBBAABBaBB', 5),
                ('AABB', 'bbaabbaabbbb', 5),
                ('AAB', 'baabaabaabBB', 5),
                ('BBa', 'AbbAAABBaBBAA', 5),
                ('AABB', 'bbaabbaabbaaaBBAABBAABBaBBAABBaBBAABBaBB', 5),
                ('AABB', 'bbaabbaaaBBAABBaBBAABBAAbbaabb', 5),
                ('AABB', 'bbaabbaabbaaaBBAABBAAbbaaBaabb', 5),
                ('AABB', 'bbaabbaabbbbaaBaaBaabbaabb', 5),
                ('AABBAAb', 'BaabbaaBaabbaaBaabbbAAb', 5),
                ('BBa', 'AbbAbbAAABBAA', 5)]

def triple(arg):
    u,v,k=arg
    return (canon(u),canon(power(u,k)+v),canon(power(u,k-5)+v))

def main():
    words="AB Ab AAB AAb ABB Abb AABB AAbb AABaB AAbab ABAbb ABBAb AABAAb ABBaBB AABBAAb AABBAAbb AABBaaBB AABBAAbab AABBAAbbAbb AABBaBBAAbb".split()
    mainrows=list(map(triple,proof()))
    rows=mainrows+list(map(triple,supplements()))
    known=set(map(canon,words))|{''}
    print(len(known)-1, "mixed roots including ab, maximum length",max(map(len,words)))
    while True:
        n=len(known)
        for u,l,r in rows:
            if u in known:
                if l in known:known.add(r)
                if r in known:known.add(l)
        if n==len(known):break
    missing={u for u,l,r in mainrows}-known
    print("missing",missing)
    odd=set()
    for eq in mainrows:
        for w in eq:
            if w:odd.symmetric_difference_update({w})
    print(len(mainrows),"rows,",len(rows)-len(mainrows),"propagation rows, odd terms",sorted(odd))
    if missing or odd!={canon('ab')} or len(words)!=20:raise ValueError("certificate failure")

if __name__=="__main__":
    main()
