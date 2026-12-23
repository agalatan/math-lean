from collections import Counter,deque
from itertools import product
from pathlib import Path
import sys
def step(p,c,m):
    r=p//125;i,j,k=p%125//25,p%25//5,p%5
    if c=='x':return r*125+(i+1)%5*25+j*5+(k+j)%5
    g=i**4+2*i*j+(i+3)*k
    a,b,d,e=2+i+4*g,i+2*i**3+g,4+3*i+i**3+4*g,i+2*i**3
    x=(r%5+2*a+3*b+4*e)%5
    y=(r//5+a+2*b+d+4*e)%5
    return (5*y+x)%(m//125)*125+i*25+(j+3*(i+3)**2)%5*5+(k+j+2*i**3+i)%5
def inv(w):return w[::-1].swapcase()
def pos(w):return ''.join(c if c.islower() else c.lower()*4 for c in w)
def comm(x,y):return inv(x)+inv(y)+x+y
def triple(k=3):
    p=q=['xy','xyx','xyyx']
    for _ in range(k):
        p,q=([p[j]+q[(j+1)%3]+p[(j+2)%3]for j in range(3)],[q[(j+2)%3]+p[(j+1)%3]+q[j]for j in range(3)])
    a,b,c=[p[j%3]+q[(j+1)%3]for j in range(2-k,5-k)]
    return a+inv(b),b+inv(c),c
u,v,w=triple()
rho=comm(comm(v,u),u)
base=['x','y','xy','xyy','xxy','xxxy','xyyy','xxyy','xxyxY','yXYxx','xxyyxY']
def add(x,y,t):
    v=x.copy()
    for i,a in y.items():
        b=(v.get(i,0)+t*a)%5
        if b:v[i]=b
        elif i in v:del v[i]
    return v
def vec(xs):
    return {i:t%5 for i,t in Counter(xs).items()if t%5}
class Sweep:
 def __init__(self,m):
    self.m=m
    self.nxt=[[step(n,c,m) for c in 'xy']for n in range(m)]
    self.tree=set();self.rep={0:''};q=[0]
    for i in q:
        for j,k in enumerate(self.nxt[i]):
            if k not in self.rep:
                self.rep[k]=self.rep[i]+'xy'[j];q.append(k);self.tree.add(2*i+j)
    assert len(self.rep)==m
    self.words={}
    self.rows={}
    for i,s in enumerate(base):
        seen=set()
        for p in range(m):
            if p in seen:continue
            pp=p
            for _ in range(5):seen.add(pp);pp=self.walk(pp,s)[0]
            assert p==pp
            self.insert(i*m+p,p,s*5)
    if m==625 and self.walk(0,u)[0]==0:
        for j,s in enumerate([u,v,w]):self.insert(len(base)*m+j,0,s)
 def walk(self,p,s):
    seq=[]
    for c in pos(s):
        j=int(c=='y')
        seq.append(2*p+j)
        p=self.nxt[p][j]
    return p,seq
 def insert(self,j,p,s):
    y,q=self.walk(p,s);assert p==y
    self.words[j]=q
    self.rows[j]=vec(i for i in q if i not in self.tree)
