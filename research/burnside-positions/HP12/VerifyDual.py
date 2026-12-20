# codex-2f29. Independent dual checks for the two truncated algebras.
# No row reduction. Check lambda(prefix * relation * suffix) for all contexts.
from itertools import product, permutations, combinations_with_replacement
from collections import Counter
from pathlib import Path
assert __debug__
def mul(a,b):
    c=Counter()
    for u,x in a.items():
        for v,y in b.items():
            w=u+v
            if len(w)<=13 and '00000' not in w and '11111' not in w:c[w]+=x*y
    return {k:x%5 for k,x in c.items() if x%5}
def bracket(a,b):
    c=Counter(mul(a,b))
    c.subtract(mul(b,a))
    return {k:x%5 for k,x in c.items() if x%5}
def times(l):
    a={'':1}
    for t in l:a=mul(a,t)
    return a
def fifth(s):
    f=times([{'':1,bit:1} if a.islower() else {bit*i:(-1)**i for i in range(5)}
             for a,bit in zip(s,('0' if c.lower()=='x' else '1' for c in s))])
    assert f.pop('')==1
    return times([f]*5)
def deep():
    # Coefficients of the generic fifth power with degree-2 part a scalar bracket.
    atoms=[{'01':1,'10':-1}]+[{''.join(t):1} for n in (3,4,5)
                                    for t in product('01',repeat=n)]
    for k in range(4):
        for other in combinations_with_replacement(range(1,len(atoms)),k):
            if sum(len(next(iter(atoms[i])))-2 for i in other)>3:continue
            val=Counter()
            for order in set(permutations((0,)*(5-k)+other)):
                val.update(times([atoms[i] for i in order]))
            yield {w:c%5 for w,c in val.items() if c%5}
def functional(label):
    return {bin(int(a))[3:]:int(b) for a,b in (r.split() for r in Path(label+'.txt').read_text().splitlines())}
def check_dual(f,rels,test):
    # Iterate subwords of supported monomials. All other evaluations are zero.
    contexts={}
    for s,u in f.items():
        assert '00000' not in s and '11111' not in s
        for i in range(len(s)):
            for j in range(i+5,len(s)+1):
                contexts.setdefault(s[i:j],[]).append(((s[:i],s[j:]),u))
    for r in rels:
        t=Counter()
        for w,c in r.items():
            assert len(w)>=5
            for key,v in contexts.get(w,[]):t[key]+=c*v
        assert all(m%5==0 for m in t.values())
    q=sum(f.get(w,0)*v for w,v in test.items())%5
    assert q!=0
    return q

def main():
    words={'Nielsen':'x y XY Xy XXY XXy XYY Xyy XXYY XXyy XYXy XYxY YXYXY YXYXYY YxYxY XYXYXX',
           'Squared':'x y XY Xy XXY XXy XYY Xyy XXYY XXyy XYXy XYxY YXYXY YXYXYY XXYXXy XXYxxY YXXYXXY YXXYXXYY'}
    x={'0':1}
    y={'1':1}
    z=y
    for s in 'xyyxyxyyxxx':z=bracket(z,x if s=='x' else y)
    targets={'zx':bracket(z,x),'zy':bracket(z,y),'extra':fifth('xxyxY')}
    universal=list(deep())
    assert len(universal)==341
    print('deep coefficient polynomials',len(universal))
    for name,l in words.items():
        rels=universal+[fifth(w) for w in l.split()]
        for test,h in targets.items():
            if name=='Squared' and test=='zx':continue
            f=functional(name+'-'+test)
            print(name,test,'support',len(f),'separating value',check_dual(f,rels,h))
if __name__=='__main__':main()
