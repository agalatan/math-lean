"""Unique signed counts modulo five forced by the central extension over R."""
from collections import Counter
import sys
def canonical(s):
    v=''.join(str(5-int(c)) for c in s[::-1])
    return min(s,s[2:]+s[:2],v[1:]+v[:1],v[3:]+v[:3])
def code(s):
    w=[]
    for c in s:
        if len(w)%2==(c.lower()=='y'): w.append(0)
        w[-1]=(w[-1]+(1 if c.islower() else -1))%5
    assert len(w)%2==0 and 0 not in w
    return ''.join(map(str,w))
def characters(src):
    assert next(src).split()==['checks','7140','rank','562','of','595']
    words={w:list(map(int,t)) for w,t in map(str.split,src)}
    names=[w for w in words if w.isalpha()]
    assert len(names)==31 and all(len(t)==31 for t in words.values())
    A=[words[w]+[int(i==j) for j in range(31)] for i,w in enumerate(names)]
    for i in range(31):
        j=next(j for j in range(i,31) if A[j][i])
        A[i],A[j]=A[j],A[i]
        A[i]=[x*pow(A[i][i],-1,5)%5 for x in A[i]]
        for j in range(31):
            if i!=j:
                A[j]=[(x-A[j][i]*y)%5 for x,y in zip(A[j],A[i])]
    laws={canonical(code(w)) for w in names if len(code(w))==4}
    out={}
    for w in sorted(words):
        if not (w.isdigit() and len(w)==4 and w[:2]!=w[2:] and canonical(w) not in laws):continue
        X=[sum(z*a[31+i] for z,a in zip(words[w],A))%5 for i in range(31)]
        assert all(sum(x*words[v][j] for x,v in zip(X,names))%5==words[w][j] for j in range(31))
        out[w]=X
    assert len(out)==156
    for w,X in out.items():
        assert X==out[w[2:]+w[:2]]
        v=''.join(str(5-int(c)) for c in w[::-1])
        assert out[v[1:]+v[:1]]==[(-x)%5 for x in X]
    return [code(w) for w in names],{w:X for w,X in out.items() if w==canonical(w)}
if __name__=='__main__':
    names,D=characters(sys.stdin)
    print('order',*names)
    print('support',sorted(Counter(sum(x!=0 for x in X) for X in D.values()).items()))
    print('cost',sorted(Counter(sum(min(x,5-x) for x in X) for X in D.values()).items()))
    for w,X in D.items():
        print('type',w,'support',sum(x!=0 for x in X),'cost',sum(min(x,5-x) for x in X),''.join(map(str,X)))
