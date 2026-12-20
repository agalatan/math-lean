# codex-2f29. Collect to class 13 over Z, with explicit pivots z, [z,x], [z,y].
from magnus import N,code,word,swap,magnus,lead,Counter,lru_cache
import sys,re,csv,json
from pathlib import Path
assert __debug__ and N==13
def islyn(s):return all(s<s[i:] for i in range(1,len(s)))
def lyns(n):
    return [s for i in range(1<<n) if islyn(s:=word(i,n))]
def tree(s):
    if len(s)==1:return s
    for i in range(1,len(s)):
        if islyn(s[i:]):
            assert islyn(s[:i])
            return (tree(s[:i]),tree(s[i:]))
    raise ValueError(s)
def show(t):
    if isinstance(t,str):return t
    return '['+show(t[0])+','+show(t[1])+']'
def left(s):
    t=s[0]
    for v in s[1:]: t=(t,v)
    return t
Z=left('yxyyxyxyyxxx')
PIVOTS={'x'*6+'y'*6:Z,'x'*7+'y'*6:(Z,'x'),'x'*6+'y'*7:(Z,'y')}
def addmul(r,a,b,e):
    for i,u in a.items():
        for j,v in b.items():r[i+j]=r.get(i+j,0)+u*v*e
def comm(r,a,b):
    addmul(r,a,b,1)
    addmul(r,b,a,-1)
def clean(a):return {i:v for i,v in a.items() if v}
@lru_cache(None)
def jets(t):
    # For A=1+a and B=1+b, [A,B]=1+(BA)^(-1)(ab-ba).
    if isinstance(t,str):return {t:1},{}
    l,r=t
    a,aa=jets(l)
    b,bb=jets(r)
    p,q={},{}
    comm(p,a,b)
    comm(q,a,bb)
    comm(q,aa,b)
    if isinstance(l,str):addmul(q,a,p,-1)
    if isinstance(r,str):addmul(q,b,p,-1)
    return clean(p),clean(q)
class Graded:
    def __init__(self,repo):
        data=(Path(repo)/'research/burnside-5/Burnside5/Core/HWWData.lean').read_text()
        self.rows={(int(a),int(b)):json.loads(c) for a,b,c in re.findall(
            r'\(\((\d+),(\d+)\),(\[[,\d]+\])\)',data)}
        self.w={1:1,2:1}
        for (a,b),c in self.rows.items():
            if len(c)==1:self.w[c[0]]=self.w[a]+self.w[b]
        assert len(self.w)==34 and self.w[34]==12 and len(self.rows)==151
        for (a,b),r in self.rows.items():
            assert all(self.w[i]>=self.w[a]+self.w[b] for i in r)
    @lru_cache(None)
    def ev(self,t):
        if t=='x':return {1:1}
        if t=='y':return {2:1}
        ans=Counter()
        for i,u in self.ev(t[0]).items():
            for j,v in self.ev(t[1]).items():
                for k in self.rows.get((max(i,j),min(i,j)),[]):
                    if self.w[k]==self.w[i]+self.w[j]:ans[k]+=u*v*(1 if i>j else -1)
        return {k:v%5 for k,v in ans.items() if v%5}
def subtract(d,p,q):
    for s,k in p.items():d[s]=d.get(s,0)-q*k
def collect(c,z,repo):
    assert jets(Z)==(lead(z,12),lead(z,13))
    gr=Graded(repo)
    assert gr.ev(Z)=={34:1}
    src=[c,swap(c)]
    residual=[{n:lead(t,n) for n in (12,13)} for t in src]
    out=[]
    for n in (12,13):
        for s in lyns(n):
            t=PIVOTS.get(s,tree(s))
            p,q=jets(t)
            assert min(p)==s and abs(p[s])==1
            row=[]
            for d in residual:
                v=d[n].get(s,0)*p[s]
                row.append(v)
                subtract(d[n],p,v)
                if n==12:subtract(d[13],q,v)
            im=gr.ev(t)
            assert not set(im)-{34}
            out.append((n,s,show(t),*row,im.get(34,0)))
        assert all(not clean(d[n]) for d in residual)
    return out
def report(out):
    with open('brackets.csv','w',newline='') as f:
        w=csv.writer(f)
        w.writerow(['weight','index','bracket','xy','yx','image_in_R_exponent_of_z'])
        w.writerows(out)
    for n in (12,13):
        rows=[r for r in out if r[0]==n]
        print('weight',n,'total',len(rows))
        for a,b in [(1,0),(0,1),(1,1),(1,-1)]:
            v=[a*x+b*y for _,s,t,x,y,k in rows]
            image=sum(c*r[-1] for c,r in zip(v,rows))%5
            assert image==0
            print((a,b),'nonzero',sum(bool(e) for e in v),'mod 5',sum(e%5!=0 for e in v),
                  'image in R',image)
            if (a,b)==(1,1) and n==12:
                for r,e in zip(rows,v):
                    if e%5:print('   sum',r[1],e%5)
        for _,s,t,x,y,k in rows:
            if s in PIVOTS:print(s,'pivot',x,y,'mod 5',x%5,y%5,'image',k)
    assert len(out)==335+630
if __name__=="__main__":
    c,z=magnus()
    report(collect(c[-1],z,sys.argv[1]))
