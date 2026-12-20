# Burnside-Nielsen/Check.py
"""Two-step obstruction. Use Python 3 and NumPy, without -O."""
import os
for var in ['OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS','BLIS_NUM_THREADS']:
 os.environ[var]='1'
import numpy as np
from itertools import product
if not __debug__: raise RuntimeError("Enable assertions")
data=np.load('Moments.npz',allow_pickle=False)
W=data['W'].astype(str).tolist()
Q=data['Q'].astype(np.int64)
D=data['D'].astype(np.int64)
F=data['F'].astype(np.int64)
forms=data['forms'].astype(np.int32)
n=len(W)
assert n==10801 and W[0]=='' and Q.shape==(120,120)
assert 0<=Q.min() and Q.max()<n and len(set(Q.ravel())|set(range(121)))==n
assert D.shape==F.shape==(27,n)
def inverse(s):return s[::-1].swapcase()
I=(1,0,0,1,0)
a=(1,1,0,1,1);b=(1,0,-1%5,1,1)
def mul(t,u):
 A,B,C,D,E=t;F,G,H,J,K=u
 return ((A*F+B*H)%5,(A*G+B*J)%5,(C*F+D*H)%5,(C*G+D*J)%5,(E+K)%5)
def power(t,n):
 s=I
 for k in range(n):s=mul(s,t)
 return s
U=mul(a,b);R=power(U,3)
def inv(t):
 a,b,c,d,e=t
 return (d,-b%5,-c%5,a,-e%5)
L=[I]
for g in L:
 for h in [a,b]:
  s=mul(g,h)
  if s not in L:L.append(s)
L.sort()
assert len(L)==600
def pos(g):return min(mul(g,power(a,j)) for j in range(5))
X=sorted(set(map(pos,L)))
assert len(X)==120
inds={g:X.index(pos(g))for g in L}
S=np.array([[inds[mul(g,h)]for h in X] for g in L])
P=np.empty((600,n),np.int32)
P[:,0]=0
P[:,1:121]=1+S
P[:,Q]=Q[S[:,:,None],S[:,None,:]]
assert (P[:,Q]==Q[S[:,:,None],S[:,None,:]]).all()
assert np.all(np.sort(P)==np.arange(n))
V=P.min(axis=0)
O=np.unique(V)
assert len(O)==27
T=P.argmin(axis=0)
J=np.searchsorted(O,V)
assert D[0,0]==0 and D[0,1]==-10**12
assert D.max()<=0 and D.min()>-10**13
for i,o in enumerate(O):
 stab=P[P[:,o]==o]
 for G in [F,D]:
  assert np.all(G[i,stab]==G[i])
 assert np.all(D[i]==D[J,P[T,o]])
for j in range(120):
 assert len(set(Q[j]))==120
# All entries of each floating dot product below are in 0..4, and
# the inner dimension is at most 1024. Binary32 is exact throughout.
def dot(A,B):
 assert A.shape[1]<=1024
 return (A.astype(np.float32)@B.astype(np.float32)).astype(np.int32)%5
d=9
size=2**(d+1)
I0=np.arange(1,size//2)
def append(V,ch):
 # use (1+X)^24 as inverse BEFORE imposing exponent five
 k=int(ch.lower()=='y')
 for j in range(24 if ch.isupper() else 1):
  V[:,2*I0+k]=(V[:,2*I0+k]+V[:,I0])%5
def evalword(strings):
 A=np.zeros((len(strings),size),np.uint8)
 A[:,1]=1
 for i in range(max(map(len,strings))):
  for c0 in 'xyXY':
   idx=[j for j,s in enumerate(strings) if len(s)>i and s[i]==c0]
   if idx:
    tmp=A[idx]
    append(tmp,c0)
    A[idx]=tmp
 return A
def quotient():
 piv={}
 def add(r):
  for i in range(2,size):
   if r[i]==0:continue
   if i in piv:r=(r+(5-int(r[i]))*piv[i])%5
   else:
    piv[i]=r*[0,1,3,2,4][r[i]]%5
    return
 W0=[''.join(w)*5 for j in range(1,d+1) for w in product('xy',repeat=j)]
 Y=evalword(W0);Y[:,1]=0
 for r in Y:add(r)
 done=set()
 while len(done)<len(piv):
  i=min(set(piv)-done);done.add(i)
  for t in range(2):
   r=np.zeros(size,np.uint8)
   r[2*I0+t]=piv[i][I0];add(r)
 # coordinates on the entire algebra quotient
 free=[j for j in range(1,size)if j not in piv]
 A=np.eye(size,dtype=np.int32)[:,free]
 for i in sorted(piv,reverse=True):
  A[i]=-(piv[i]@A)%5
 print('quotient dimension',len(free),flush=True)
 assert not (np.array(list(piv.values()))@A%5).any()
 assert forms.shape==(size,27) and forms.min()>=0 and forms.max()<=4
 assert not (np.array(list(piv.values()))@forms%5).any()
 c=evalword(['xyXY'])[0];c[1]=0
 for i in range(1,size):
  r=np.zeros(size,np.uint8)
  for k in c.nonzero()[0]:
   j=(i-1)*(2**(int(k).bit_length()-1))+k
   if j<size:r[j]=c[k]
  assert not (r@forms%5).any()
 return A
A=quotient()
def ev(strings):
 return evalword([s.replace('X','xxxx').replace('Y','yyyy') for s in strings])
first=W[1:121]
assert first[inds[I]]=='x'
def checkaction(g,x,y):
 tab={'x':x,'y':y,'X':inverse(x),'Y':inverse(y)}
 vec=ev([''.join(tab[t]for t in s)for s in first])
 assert np.array_equal(dot(vec,A),dot(ev(first),A)[S[L.index(g)]])
checkaction(a,'x','yx')
checkaction(b,'xY','y')
Y=ev(W)
Z=dot(Y,A)
Xinv=ev(list(map(inverse,W)))
assert np.array_equal(dot(ev(['yxYX'+s+'xyXY'for s in W]),A),Z[P[L.index(power(R,2))]])
pairs=dot(ev([s+t for s in first for t in first]),A)
ok=np.zeros(14400,dtype=bool)
cY=Y.copy()
for i in range(5):
 Z=dot(cY,A)
 ok|=np.all(pairs==Z[Q.ravel()],axis=1)
 for ch in 'xyxxxxyyyy':append(cY,ch)
assert ok.all()
print('verified all directions, rotations and two-step words',flush=True)
def bilinear(X,Y,r):
 # Split by the degree of the left monomial.
 A=[];B=[]
 for l in range(10):
  L0=np.arange(2**l,2**(l+1))
  K0=np.arange(1,2**(10-l))
  pos=K0[None,:]+((L0[:,None]-1)<<(np.array([int(k).bit_length()-1 for k in K0])[None,:]))
  C=forms[pos,r]
  if len(L0)<=len(K0):
   A.append(X[:,L0]);B.append(dot(Y[:,K0],C.T))
  else:
   A.append(dot(X[:,L0],C));B.append(Y[:,K0])
 return np.hstack(A).astype(np.float32),np.hstack(B).astype(np.float32)
def consistency():
 table=[bilinear(Xinv,Y,r)for r in range(27)]
 assert all(x.shape[1]<=1024 for x,y in table)
 z=np.full((len(O),n),2**64-1,np.uint64)
 assert 5**27<2**64
 for i in range(0,n,512):
  r=min(n-i,512);H=np.zeros((r,n),np.uint64)
  for A0,B0 in table:
   H*=5
   H+=(A0[i:i+r]@B0.T).astype(np.uint16)%5
  for k,o in enumerate(O):
   for j in np.nonzero((P[:,o]>=i)&(P[:,o]<i+r))[0]:
    np.minimum(z[k],H[P[j,o]-i,P[j]],out=z[k])
 b=z.copy()
 for k,o in enumerate(O):
  z[k]=np.minimum(z[k],b[J,P[T,o]])
 ix=z.ravel().argsort()
 a0=z.ravel()[ix];b0=D.ravel()[ix]
 assert np.all((a0[1:]!=a0[:-1])|(b0[1:]==b0[:-1]))
 print('moment labels',len(np.unique(z)),flush=True)
 assert len(np.unique(z))==65737
 return z
def positive():
 B=np.zeros((n,122),np.int64)
 B[0,0]=20
 B[1:121,1]=2
 for i in range(120):
  B[1+i,2+i]=-120
  B[Q[i],2+i]+=1;B[0,2+i]=0
 G=D-D[0]-D[0,O,None]
 assert not (G@B).any()
 N=G+(B[O]@B.T)*(10**12//400)
 assert N.max()<10**14 and N.min()>-10**14
 assert F.min()>-800000000 and F.max()<800000000
 assert max(sum(int(x)**2 for x in row)for row in F)<2**62
 R0=N*10000
 for i in range(0,n,384):
  j=min(n,i+384)
  W0=F[J[i:j,None],P[T[i:j]]]
  R0[:,i:j]-=F@W0.T
 assert R0.max()<2**62//n and R0.min()>-(2**62//n)
 gap=2*R0[np.arange(27),O]-np.sum(abs(R0),axis=1)
 print('minimum residual margin at scale 10^16',gap.min(),flush=True)
 assert gap.min()>0
def report():
 q=[inds[mul(X[0],power(R,j))]+1 for j in range(6)]
 print('distance numerators',-D[1,q])
 t=-int(D[1,q[2:]]@[1,2,2,1])
 print('T value',t,'/',6*10**12)
 assert t>2*6*10**12
# Path verification
def extra():
 def rot(k):return S[L.index(power(R,k%10))]
 def pair(i,j):return (J[i],P[T[i],j])
 def even(u,v,k):
  return [(0,Q[u,v]),pair(Q[rot(1+2*k)[v],rot(3+2*k)[u]],Q[u,v])]
 orbits=np.unique(np.min(S[S[:,0]==0],axis=0))
 tags=[];tg=[]
 for k in range(5):
  for j in orbits:
   i=0;t=rot(-2*k)[i]
   tags.append([*even(i,j,k),*even(j,t,k),pair(rot(1)[i]+1,Q[j,t]),pair(rot(1+2*k)[j]+1,Q[i,j])])
   tg.append((Q[rot(1+2*k)[j],rot(3+2*k)[i]],Q[j,t]))
 print('paths',len(tags),flush=True)
 g,h=np.array(tg).T
 # Middle letter is h(s_0), oriented forward or backward.
 lab=np.full(len(g),2**64-1,np.uint64)
 for s0 in range(120):
  rows=P[S[:,0]==s0]
  for d1,d2,t in [(g,h,first[s0]),(h,g,inverse(first[s0]))]:
   a0=Xinv[rows[:,d1]].reshape(-1,1024).copy()
   for c in t.replace('X','xxxx').replace('Y','yyyy'):append(a0,c)
   b0=Y[rows[:,d2]].reshape(-1,1024)
   # Multiply the two truncated expansions, stratifying the right
   # monomials by degree. Products contributing to each word have
   # exactly one cut per stratum.
   z=np.zeros_like(a0)
   for l0 in range(10):
    i0=2**l0
    j0=2**(10-l0)
    z[:,i0:]+=(a0[:,1:j0,None]*b0[:,None,i0:2*i0]).reshape(len(b0),-1)
   coeff=dot(z%5,forms).astype(np.uint64)
   value=coeff@np.array([5**i for i in range(26,-1,-1)],np.uint64)
   lab=np.minimum(lab,value.reshape(5,-1).min(axis=0))
 return lab,np.array(tags)

# Path verification continued
def local_psd(dist):
 from fractions import Fraction
 n=len(dist)
 G=[[Fraction(int(dist[i][0])+int(dist[j][0])-int(dist[i][j])) for i in range(n)]for j in range(n)]
 for i in range(n):
  assert dist[i][i]==0
  assert G[i][i]>=0
  if not G[i][i]:
   assert not any(G[i][i:])
  else:
   for j in range(i+1,n):
    t=G[j][i]/G[i][i]
    for k in range(i+1,n):
     G[j][k]-=G[i][k]*t
def verify_paths(keys,labels,tags,vals):
 extension=dict(zip(keys.ravel(),-D.ravel()))
 assert len(set(labels))==43
 assert len(set(labels)&extension.keys())==8
 assert len(tags)==len(vals)==160
 for x,tag,z in zip(labels,tags,vals):
  assert extension.setdefault(x,z)==z
  a,b,c,d,e,f=[-D[i,j] for i,j in tag]
  p=[0,a,b,b,a]; q=[0,c,d,d,c]; h=[10**12,e,z,f,10**12]
  def dist(i,j):
   if i%2>j%2:return dist(j,i)
   k=(j//2-i//2)%5
   return h[k] if j%2!=i%2 else q[k] if i%2 else p[k]
  local_psd([[dist(i,j)for j in range(10)]for i in range(10)])
 for k in range(5):
  i=S[L.index(power(R,1+2*k)),0]+1
  t=-D[1,i]
  d=[0,10**12,t,t,10**12]
  local_psd([[d[(i-j)%5]for i in range(5)]for j in range(5)])
 print('All 160 decagons and five pentagons passed.')

keys=consistency()
positive()
report()
assert int(-D[1,[inds[mul(X[0],power(R,j))]+1 for j in range(2,6)]]@[1,2,2,1])==15001199991140
# The first witness fails a cyclic constraint for s R^4(s) c^4.
i4=S[L.index(power(R,4)),0]
i9=S[L.index(power(R,9)),i4]
i1=S[L.index(power(R,1)),0]
u=Q[0,i4]; v=Q[i9,i1]
assert -D[0,u]==2401609267430 and -D[J[v],P[T[v],u]]==7164946466650
data2=np.load('Paths.npz',allow_pickle=False)
D=data2['D'].astype(np.int64)
F=data2['F'].astype(np.int64)
assert D.shape==F.shape==(27,n)
assert D[0,0]==0 and D[0,1]==-10**12
assert D.max()<=0 and D.min()>-10**13
for i,o in enumerate(O):
 stab=P[P[:,o]==o]
 for G in [F,D]:
  assert np.all(G[i,stab]==G[i])
 assert np.all(D[i]==D[J,P[T,o]])

ix=keys.ravel().argsort()
k0=keys.ravel()[ix];d0=D.ravel()[ix]
assert np.all((k0[1:]!=k0[:-1])|(d0[1:]==d0[:-1]))
positive()
report()
assert int(-D[1,[inds[mul(X[0],power(R,j))]+1 for j in range(2,6)]]@[1,2,2,1])>14700000000000
labels,tags=extra()
verify_paths(keys,labels,tags,data2['extra'])
