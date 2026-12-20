from degree5 import *
class Space:
 def __init__(self,n):self.B=[None]*n
 def insert(self,v):
    for i,r in enumerate(self.B):
        y=v[i]%5
        if not y:continue
        if r is None:
            self.B[i]=[x*pow(y,-1,5)%5 for x in v]
            return
        v=[(a-y*b)%5 for a,b in zip(v,r)]
 def kernel(self):
    out=[]
    for i,r in enumerate(self.B):
        if r is not None:continue
        v=[int(j==i) for j in range(len(self.B))]
        for k in range(i-1,-1,-1):
            if self.B[k]: v[k]=-sum(a*b for a,b in zip(self.B[k],v))%5
        out.append(v)
    return out

def action(p,t):
    a=[(i+1)%5+5*j for j in range(5) for i in range(5)]
    b=[(i+t)%5+5*((j+p[i])%5) for j in range(5) for i in range(5)]
    return a,b

def phases(a,b,k=9):
    n=len(a)
    M=Space(n)
    for w in rels(k):
        visited=set()
        for r in range(n):
            if r in visited:continue
            u=r
            vec=[0]*n
            for _ in range(5):
                visited.add(u)
                for c in w:
                    if c=='b':vec[u]+=1;u=b[u]
                    else:u=a[u]
            assert u==r
            M.insert(vec)
    C=Space(n)
    for v in range(1,5): C.insert([int(i//5==v)-int(b[i]//5==v) for i in range(n)])
    assert C.B.count(None)==n-4
    for i,d in enumerate(C.B):
        if d:M.insert([int(j==i) for j in range(n)])
    return M.kernel()
