from phases import *
def Hn(i,j,k):return i%5 + 5*(j%5) + 25*(k%5)
def Hd(i):return i%5, i//5%5, i//25
def Heis():
  a=[];b=[];c=[];d=[]
  for t in range(125):
    i,j,k=Hd(t)
    a.append(Hn(i+1,j,k));b.append(Hn(i,j+1,k+i))
    c.append(Hn(i-1,j,k));d.append(Hn(i,j-1,k-i))
  return {'a':a,'b':b,'A':c,'B':d}
def roots():
  for w in rels(9): yield w*5
  def inv(w):return w[::-1].swapcase()
  for v in product('ab',repeat=4):
    w='ABab'
    for x in v: w=inv(w)+inv(x)+w+x
    yield w
def rows():
  A=Heis()
  M=Space(125)
  for w in roots():
    for s in range(125):
      r=s
      z=[0]*125
      for c in w:
        if c=='b':z[r]+=1
        r=A[c][r]
        if c=='B':z[r]-=1
      assert s==r
      M.insert(z)
  C=Space(125)
  b=A['b']
  for v in range(1,25): C.insert([int(i//5==v)-int(b[i]//5==v) for i in range(125)])
  assert C.B.count(None)==101
  for i,d in enumerate(C.B):
    if d:M.insert([int(j==i) for j in range(125)])
  return M.kernel(),C
def representatives():
  U,C=rows()
  d=len(U)
  assert d==7
  J=[next(j for j in range(len(r)) if r[j]==1 and all(q[j]==0 for q in U if q!=r)) for r in U]
  def normalize(v):
    for i,r in enumerate(C.B):
      if r and v[i]:
        t=v[i]
        v=[(a-t*b)%5 for a,b in zip(v,r)]
    return v
  def cols(s):
    i,j,k=Hd(s)
    return [Hn(i+x,j+y,k+z+i*y) for x,y,z in map(Hd,range(125))]
  def express(v):
    m=[v[t] for t in J]
    assert all(v[i]==sum(m[j]*U[j][i] for j in range(d))%5 for i in range(len(v)))
    return m
  def action(s):
    I=cols(s)
    return [express(normalize([r[i] for i in I])) for r in U]
  generators=[action(1),action(5)]
  def act(z,M):
    q=[sum(a*b for a,b in zip(z,row))%5 for row in zip(*M)]
    g=pow(next(v for v in q if v),-1,5)
    return tuple(v*g%5 for v in q)
  seen=set()
  for i in range(d):
   for j in product(range(5),repeat=d-i-1):
    z=(0,)*i+(1,)+j
    if z in seen:continue
    orbit=[z]
    seen.add(z)
    for v in orbit:
     for M in generators:
      s=act(v,M)
      if s not in seen:seen.add(s);orbit.append(s)
    yield len(orbit),[sum(m*b for m,b in zip(z,l))%5 for l in zip(*U)]
  assert len(seen)==(5**d-1)//4

if __name__=='__main__':
  reps=list(representatives())
  assert Counter(n for n,v in reps)=={1:6,5:30,25:25,125:150}
  for n,v in reps:print(n,''.join(map(str,v)))
