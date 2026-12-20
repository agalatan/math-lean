from collections import Counter
T=dict((i,tuple(map(int,v))) for i,v in map(str.split,open("cols")))
M={}
def mul(v,k):return tuple(u*k%5 for u in v)
def add(a,b,l=1):return tuple((x+l*y)%5 for x,y in zip(a,b))
def rev(i):return min(i[-j:][::-1]+i[:-j][::-1] for j in range(len(i)))
def rr(i):
 j=i[::-1];return min(j[a:]+j[:a] for a in range(len(j)))
for i,v in T.items():
 for j in range(1,1+9//len(i)):
  for k in (j,-j):
   t=mul(v,k)
   if not any(t) or next(a for a in t if a)>2:continue
   if t not in M or len(i)*j<len(M[t][0].strip('-')):M[t]=(('-' if k<0 else '')+i*j,mul(T[rr(i)],k))
def rank(A):
 B={}
 for v in A:
  for i,s in enumerate(v):
   if v[i]:
    if i in B:v=add(v,B[i],-v[i])
    else:B[i]=mul(v,pow(v[i],-1,5));break
 return len(B)
def eq(v):return min(mul(v,i)for i in range(1,5))
def report(M):
 print('n',len(M),'rank',rank(M))
 P=[v for v,(i,u) in M.items()if v==u]
 N=[v for v,(i,u) in M.items()if mul(v,4)==u]
 D=[v for v,(i,u) in M.items()if v!=u!=mul(v,4) and min(v,mul(v,4))<min(u,mul(u,4))]
 print('pos',len(P),rank(P),'neg',len(N),rank(N),'pairs',len(D),rank(D))
 print('sym',rank([add(v,M[v][1])for v in D]),'antisym',rank([add(v,M[v][1],-1)for v in D]))
 print('symP',rank(P+[add(v,M[v][1])for v in D]),'antisymN',rank(N+[add(v,M[v][1],-1)for v in D]))
 print([M[v][0]for v in D])
 return P,N,D
P,N,D=report(M)
target=tuple(map(int,'243204443430114400424103312314433'))
def decomp(A,y):
 B={}
 K=[]
 T=[0]*len(A)
 for i,v in enumerate(A+[y]):
  c=[0]*(len(A)+1);c[i]=1
  for j in range(len(v)):
   if v[j]:
    if j in B:
     f,g=B[j];c=add(c,g,-v[j]);v=add(v,f,-v[j])
    else:
     n=pow(v[j],-1,5)
     B[j]=(mul(v,n),mul(c,n));break
  else:K.append(c)
 assert K[-1][-1]==1
 return mul(K[-1][:-1],-1),[u[:-1]for u in K[:-1]]
A=[add(v,M[v][1],-1)for v in D]
S=[add(v,M[v][1])for v in D]
seed,_=decomp(A+P,target)
seed=mul(seed[:len(A)],2)
t,_=decomp(A,tuple(sum(u[i]*c for u,c in zip(A,seed))%5 for i in range(33)))
sec,K=decomp(A,tuple(sum(u[i]*c for u,c in zip(A,seed))%5 for i in range(33)))
def allsol(seed,K):
 if not K:yield seed
 else:
  for i in range(5):yield from allsol(add(seed,K[-1],i),K[:-1])
E=sorted((sum(min(i,5-i)for i in s),s) for s in allsol(seed,K))
print(Counter(w for w,x in E),E[:4])
print('super anti9',min(sum(min(i,5-i)for v,i in zip(D,s)if len(M[v][0].strip('-'))==9)for _,s in E))
def compress(v):
 return decomp(P,v)[0]
_,Kp=decomp(P,(0,)*33)
target2=tuple((2*target[i]-sum(c*u[i]for c,u in zip(seed,A)))%5 for i in range(33))
data=[compress(v)for v in [target2]+S+[mul(p,2)for p in P]]
active=[i for i in range(len(P))if any(c[i]for c in data)]
assert len(active)==18
with open('split','w')as f:
 for c in data:print(''.join(str(c[i])for i in active),file=f)
 for w,s in E:print(w,''.join(map(str,s)),file=f)
def sg(v):
 if v in M:return M[v][0]
 return ('-' if M[mul(v,4)][0][0]!='-'else '')+M[mul(v,4)][0].strip('-')
with open('split.names','w')as f:
 for v in D:print(sg(v),sg(M[v][1]),file=f)
 for v in P:print(sg(v),file=f)
assert len(M)==80 and len(P)==38 and len(N)==0 and len(D)==21
assert rank(P+S)==18 and rank(A)==15 and rank(P+A)==33
assert len(E)==15625 and len(set(E))==15625 and E[0][0]==13
seen=set()
for v in D:
 for u in [v,M[v][1]]:
  c=min(u,mul(u,4))
  assert c not in seen
  seen.add(c)
  assert len(sg(u).strip('-'))==len(sg(v).strip('-'))
assert len(seen)==42 and not any(min(p,mul(p,4))in seen for p in P)
assert [len(sg(v).strip('-'))==9 for v in D]==[False]*9+[True]*12
