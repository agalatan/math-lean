# review15c/audit.py
from collections import Counter
import ctypes,itertools,json,math,sys,time
from pathlib import Path
import numpy as np
from itertools import product,combinations,combinations_with_replacement
from functools import lru_cache
K=range(5)
reps='xy xY y xyy xYY'.split()
Z='bdefghijkln'
start=time.time()
def report(*args):
 print('%.2f'%(time.time()-start),*args,flush=True)
lib=ctypes.CDLL(str(Path(__file__).with_name('field.so')))
ptr=lambda a:ctypes.c_void_p(a.ctypes.data)
def eliminate(X,lim=None,reduce=False):
 if X.dtype==np.uint8:Y=X.copy(order='C')
 else:Y=np.ascontiguousarray(X%5,dtype='u1')
 n,m=Y.shape;P=np.empty(n,np.int32)
 if lim is None:lim=m
 r=lib.row_ops(n,m,lim,ptr(Y),ptr(P),int(reduce))
 return Y,P[:r]
def basis(A):
 B,p=eliminate(A)
 return B[:len(p)].copy()
def kernel(A):
 B,p=eliminate(A,reduce=True)
 R=np.eye(B.shape[1],dtype=np.int32)
 R[p]=-B[:len(p)].astype(np.int32)%5
 return np.delete(R,p,axis=1)
def affine(A):
 B,p=eliminate(A,reduce=True)
 if len(p) and p[-1]==B.shape[1]-1:return None
 R=np.eye(B.shape[1],dtype=np.int32)
 R[p]=-B[:len(p)].astype(np.int32)%5
 return np.delete(R,p,axis=1)
def project(F,B):
 # F and B are row vectors indexed by equations. Project B modulo the span of F.
 n=len(F)
 if not n:return B.copy()
 C,p=eliminate(np.column_stack((F.T,B.T)),n)
 return np.ascontiguousarray(C[len(p):,n:].T)
def rel(F,B):
 return project(F.T,B.T).T
def mul(A,B):
 # All summands are exact integers, at most 4*4 with < 10000 terms.
 assert A.shape[1]<10000
 return ((A%5).astype('f8')@(B%5).astype('f8')).astype('i4')%5
def norm(x):return np.frombuffer(x.encode(),dtype='u1')-48
def readtargets(goal):
 # The target list consists of 15625 ASCII digit strings.
 with open('shift14.json','rb')as f:
  assert f.read(1)==b'['
  blocks=[[] for _ in K]
  for i in range(15625):
   assert f.read(1)==b'"'
   row=np.frombuffer(f.read(len(goal)),dtype='u1')-48
   assert row.max()<5
   blocks[i%5].append(row)
   assert f.read(2)==(b'",' if i<15624 else b'"]')
  assert not f.read(1)
 out=[]
 for block in blocks:
  T=np.array(block)
  out.append(np.vstack([T[0],basis((T+5-T[0])%5)]))
 assert (out[0][0]==goal).all()
 return out
def differences(data):
 # Direct multidimensional finite differences by successive one-coordinate transforms.
 letters={w:chr(97+i)for i,(_,w) in enumerate(data['lifts'])}
 weights={letters[w]:k for k,w in data['lifts']}
 labels=[];S=[]
 for s,l,r in data['evals']:
  t=''.join(letters[j] for j in l)
  if t.count('a')>4:continue
  assert t==''.join(sorted(t)) and max(Counter(t).values(),default=0)<=4
  labels.append((s,t));S.append(norm(r))
 X=np.stack(S);del S
 idx={key:i for i,key in enumerate(labels)}
 assert len(idx)==len(X)and X.max()<=4
 for w in letters.values():
  # Descending multiplicity leaves the actual previous grid values in place.
  for e in range(4,0,-1):
   for j,(s,t)in enumerate(labels):
    if t.count(w)!=e:continue
    for b in range(1,e+1):
     k=idx[s,t.replace(w,'',b)]
     X[j]=(X[j]+(((-1)**b*math.comb(e,b))%5)*X[k])%5
 return X,labels,weights
def load():
 with open('logs14.json')as f:data=json.load(f)
 goal=norm(data['goal'])
 assert data['reps']==['x']+reps
 X,L,weights=differences(data)
 del data
 report('grid',X.shape)
 blocks=readtargets(goal)
 report('shift bases',list(map(len,blocks)))
 H=[]; other=[]; free=[]
 for j,(s,t) in enumerate(L):
  if s=='0':free.append(j);continue
  if t=='':continue
  if s=='x':
   if 'm'in t:continue
   (H if weights[t[-1]]<=5 else free).append(j)
  else:
   if 'n' in t:continue
   tail=t.lstrip('abc')
   if len(tail)>=3 or (len(tail)>=2 and weights[t[-1]]>5 and 'm' not in tail) or weights[t[-1]]>=10:free.append(j)
   else:other.append(j)
 M=project(X[free],np.vstack([X[H+other],*blocks]))
 del X
 T=basis(M.T).T
 B=np.split(T[len(H)+len(other):],np.cumsum(list(map(len,blocks)))[:-1])
 A=T[:len(H)]
 N=T[len(H):len(H)+len(other)]
 names=[L[j][1] for j in H]
 idx=[(reps.index(L[j][0]),L[j][1])for j in other]
 report('projected',T.shape,'horizontal',len(A))
 # The preliminary sign check frees all shifts and horizontal contributions.
 more=[x for (s,t),x in zip(idx,N)if weights[t[-1]]>7]
 F=np.vstack([A,*more,*[b[1:]for b in B],*[(5+b[:1]-B[0][:1])%5 for b in B[1:]]])
 subset=[j for j,(s,t)in enumerate(idx)if 'm' not in t and weights[t[-1]]<=7]
 compressed=basis(project(F,np.vstack([N[subset],B[0][0]])).T).T
 report('preliminary',compressed.shape)
 return names,A,idx,N,B,([idx[j]for j in subset],compressed[:-1],compressed[-1])
def monomial(points,digits,tag):
 y=np.ones(len(points),dtype='i4')
 for a,c in Counter(tag).items():
  z=points[:,digits.index(a)]
  for i in range(c):y=y*(z-i)
  y//=math.factorial(c)
 return y%5
def plan(idx):
 tags={}
 for col,(s,t)in enumerate(idx):
  h=t.lstrip('abc')
  prefix=t[:len(t)-len(h)]
  tags.setdefault(h,{}).setdefault(s,[]).append((prefix,col))
 vals=np.array(list(product(K,repeat=3)),dtype='i4')
 mats=[]
 for h,G in tags.items():
  lower=[k for k,j in G[0]]
  assert all(lower==[k for k,j in G[s]]for s in K)
  coeff=np.column_stack([monomial(vals,'abc',k)for k in lower])
  select=np.array([[j for k,j in G[s]]for s in K])
  mats.append((h,coeff,select))
 return mats
def fixed(P,A,r,a):
 # Every high monomial is multiplied by the actual binomial prefix on each root.
 iso=np.array([25*j+b for (_,j,_),b in zip(r,a)]).reshape(5,3)
 coef=np.array([w for i,j,w in r],dtype='i4').reshape(5,3,1)
 assert [i for i,j,w in r]==[s for s in K for _ in range(3)]
 terms={}
 for h,c,j in P:
  z=(c[iso]@A[j]*coef).reshape(15,-1)%5
  terms[h]=z
 L=np.vstack([terms.pop(d) for d in 'defghijkl'])
 Q=np.vstack([terms.pop(d+e)for d,e in combinations_with_replacement('defghijkl',2)])
 C=terms.pop('').sum(0)%5
 return np.vstack(list(terms.values())),L,Q,C
@lru_cache(None)
def grid(n):
 # Constant, unit points and sums of two units interpolate every quadratic.
 i,j=np.triu_indices(n)
 G=np.zeros((n+1,1+n+len(i)),np.int32)
 G[-1,:]=1
 G[:n,1:n+1]=np.eye(n)
 G[i,1+n+np.arange(len(i))]+=1
 G[j,1+n+np.arange(len(i))]+=1
 return G,i,j
def evaluate(T,L,Q):
 X=mul(T,grid(T.shape[1]-1)[0])
 V=X[:135].reshape(9,15,-1)
 products=np.vstack([V[i]*V[j] if i!=j else 3*V[i]*(V[i]-1)for i,j in combinations_with_replacement(range(9),2)])
 return (mul(L.T,X)+mul(Q.T,products))%5
def signature(r,p,idx,M,y):
 F,L,Q,C=fixed(idx,M,r,p)
 V=project(F,np.vstack([L,-y.astype(int),C,Q]))
 L=V[:137];Q=V[137:]
 T=affine(rel(Q.T,L.T))
 while T is not None:
  n=T.shape[1]-1; G,i,j=grid(n)
  A=evaluate(T,L,Q)
  c=A[:,0:1]
  Hess=(A[:,1+n:]-A[:,1+i]-A[:,1+j]+c)%5
  R=affine(rel(Hess,np.column_stack([A[:,1:1+n]-c,c])))
  if R is None:return
  if len(R)==R.shape[1]:
   assert not A.any()
   return T
  T=mul(T,R)
def sign(r,p):
 e=set()
 for i,(_,beta)in enumerate([(1,1),(1,-1),(0,1),(1,2),(1,-2)]):
  a,b,w=[],[],[]
  for (s,x,y),k in zip(r,p):
   if s!=i:continue
   a.append(x);b.append(k//5);w.append(y)
  assert len(a)==3 and len(set(a))==3 and sum(w)%5==0 and sum(x*y for x,y in zip(a,w))%5==0
  e.add(beta*sum(x*y for x,y in zip(b,w))*pow(sum(x*x*y for x,y in zip(a,w)),-1,5)%5)
 assert len(e)==1
 return e.pop()
def preliminary(pre):
 idx,A,y=pre
 P=plan(idx);cases=[];C=Counter()
 for i,(r,p,t)in enumerate(json.load(open('remaining.json'))):
  Zs=sign(r,p)
  U=signature(r,p,P,A,y)
  if U is None:
   assert Zs==4
   C['minus']+=1
  else:
   assert Zs==1 and U.shape==(137,38)
   assert len(basis(U[:45,:-1].copy()))==9
   C['plus']+=1
   cases.append((i,r,p,U))
 report('signs',C)
 assert C=={'minus':40,'plus':20}
 return cases
def horizontal(data,A,B,U,x):
 F,L,Q,C=data
 E=U[-2].copy()
 E[-1]-=x
 V=mul(U,affine(E[None]))
 assert V.shape==(137,37)and not V[-2,:-1].any()and V[-2,-1]==x
 M=evaluate(V[:135],L,Q)+C[:,None]
 D=project(np.vstack([F,(M[:,1:]-M[:,:1]).T]),np.vstack([A,*B,M[:,0]]))
 H=D[:len(A)]
 for y,G in enumerate(np.split(D[len(A):-1],np.cumsum(list(map(len,B)))[:-1])):
  rhs=(D[-1].astype(int)-x*G[0].astype(int))%5
  yield basis(project(G[1:],np.vstack([H,rhs])).T).astype('i4')
@lru_cache(None)
def terms(names,stage):
 # 0 pure (a,c), 1 first upper entries, 2 second including b.
 labels={};discard=[]
 for i,t in enumerate(names):
  s=t.replace('a','').replace('c','')
  if (stage==0 and s)or(stage==1 and len(s.lstrip('b'))>1)or(stage==2 and len(s)>2):
   discard.append(i);continue
  prefix=''.join(d for d in t if d in 'ac')
  labels.setdefault(s,[]).append((prefix,i))
 ordered=sorted(labels,key=lambda s:(len(s),s))
 assert ordered[0]==''
 table=np.zeros((25,len(labels),len(names)),np.int32)
 points=np.array(list(product(K,repeat=2)),np.int32)
 for i,k in enumerate(ordered):
  for t,j in labels[k]:
   table[:,i,j]=monomial(points,'ac',t)
 assert stage!=2 or ordered==['',*Z,*[x+y for x,y in combinations_with_replacement(Z,2)]]
 return discard,table
def slots(names,H,stage):
 J,table=terms(names,stage)
 X=H.copy();X[:,J]=0
 N=rel(H[:,J],X)
 L=table.shape[1]
 R=mul(table.reshape(-1,len(names)),N[:,:-1].T).reshape(25,L,-1)
 if stage==2:
  for i,j in enumerate(combinations_with_replacement(range(len(Z)),2)):
   if j[0]==j[1]:
    k=1+len(Z)+i
    R[:,k]=R[:,k]*3%5
    R[:,1+j[0]]=(R[:,1+j[0]]-R[:,k])%5
 return R,N[:,-1].astype('i4')
cached={}
def sparse(names,H):
 R,rhs=slots(names,H,0)
 u,p=eliminate(np.vstack([np.column_stack([R[:,0,:].T,rhs]),np.r_[np.ones(25,dtype=int),0]]),reduce=True)
 u=u[:len(p)].astype('i4')
 key=u.tobytes()
 if key in cached:return cached[key]
 k=len(u);assert k<=26
 weights=5**np.arange(k,dtype=np.int64)
 B=u[:,:-1].T
 # Arrays of all supports of size 0,1,2,3.
 parts=[]
 for n in range(4):
  I=np.array(list(combinations(range(25),n)),np.int32)
  W=np.array(list(product(range(1,5),repeat=n)),np.int32)
  A=(W@B[I]).reshape(-1,k)%5
  U=np.repeat(I,len(W),axis=0);V=np.tile(W,(len(I),1))
  assert len(U)==len(V)==len(A)
  parts.append((A,U,V))
 masks=[]
 for n in range(7):
  left,nright=n//2,n-n//2
  A,I,W=parts[left]
  M,L,V=parts[nright]
  c=A@weights
  s=np.argsort(c)
  d=(-M-u[:,-1])%5@weights
  starts=np.searchsorted(c[s],d);end=np.searchsorted(c[s],d,'right')
  for j in np.flatnonzero(starts!=end):
   for i in s[starts[j]:end[j]]:
    if left and I[i,-1]>=L[j,0]:continue
    ix=np.r_[I[i],L[j]]
    w=np.r_[W[i],V[j]]
    assert not ((w@B[ix]+u[:,-1])%5).any()
    masks.append((ix,w))
 out=[]
 for I,w in masks:
  for m in range(1+(6-len(I))//2):
   for A in combinations(sorted(set(range(25))-set(I)),m):
    out.append((tuple([*I,*A]),tuple([*w,*([0]*m)])))
 report('mass rank',k,'patterns',Counter(len(i)for i,w in masks),'supports',len(out))
 cached[key]=out
 return out
def early(S,R,rhs):
 out=[]
 for I,w in S:
  if not I:
   assert rhs.any()
   continue
  X=R[list(I)]
  y=rhs+np.array(w)@X[:,0]
  P=X[:,1:].reshape(-1,len(y))
  if not project(P,y[None]).any():out.append((I,w))
 return out
def pairs_check(X,c):
 n=len(X)
 if n!=3:return 'different'
 k=len(Z)
 D=X[:,1:k+1,:].reshape(n*k,-1)
 B=X[:,1+k:,:]
 L=np.vstack([D,c])
 T=affine(project(B.reshape(-1,len(c)),L).T)
 if T is None:return 'direct'
 a,b=np.triu_indices(k)
 F=np.zeros((n,k,k,len(c)),dtype='i4')
 F[:,a,b]=B;F[:,b,a]=B
 for j in range(k):F[:,j,j]*=2
 while True:
  # For each possible E in the current affine space, multiply the
  # projected raw second equations by unit vectors in the midpoint.
  d=T.shape[1];G=T[:-1].reshape(n,k,d)
  mix=(G.transpose(0,2,1)@F.reshape(n,k,-1)).reshape(n*d*k,-1)
  A=affine(project(mix,mul(T.T,L)).T)
  if A is None:return 'paired'
  if len(A)==A.shape[1]:return ('remain',d-1)
  T=mul(T,A)
def run():
 names,A,idx,N,B,pre=load()
 names=tuple(names)
 cases=preliminary(pre);D=plan(idx);totals=Counter()
 for i,r,p,U in cases:
  data=fixed(D,N,r,p)
  for x in range(1,5):
   for v,H in enumerate(horizontal(data,A,B,U,x)):
    S=sparse(names,H)
    R,rhs=slots(names,H,1);Q,c=slots(names,H,2)
    assert len(S)==2666 and sum(not I for I,w in S)==1 and rhs.any()
    out=early(S,R,rhs)
    assert all(len(I)==3 and not any(w)for I,w in out)
    result=Counter(pairs_check(Q[list(I)],c)for I,w in out)
    if set(result)-{'paired','direct'}:
     report('inspect',i,x,v,result)
    totals.update(result);totals['tested']+=len(S);totals['systems']+=1
  report(i,totals)
 assert totals['systems']==400 and totals['tested']==1066400
 assert totals['paired']+totals['direct']==8776 and set(totals)=={'paired','direct','tested','systems'}
 report('All horizontal supports of cost at most six excluded.')
if __name__=='__main__':run()
