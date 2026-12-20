"""Exact expansion in F5, retaining X-degree <=3, Y-degree <=5.
A term (u,i,j) means u * p^i q^j in the algebra F5[p,q]<X,Y>.
"""
from collections import Counter
from math import factorial
from itertools import product
def plus(*terms):
 d=Counter()
 for t in terms:d.update(t)
 return {k:x%5 for k,x in d.items() if x%5}
def times(a,b):
 d=Counter()
 for (u,p,q),x in a.items():
  for (v,r,s),y in b.items():
   t=u+v
   if t.count('X')<=3 and t.count('Y')<=5:d[t,p+r,q+s]+=x*y
 return plus(d)
def scale(a,t):
 return {(u,p,q):x*t%5 for (u,p,q),x in a.items()}
def mul(a,*t):
 for b in t:a=times(a,b)
 return a
A={('',0,0):1,('X',0,0):1}
Ai={('X'*k,0,0):(-1)**k for k in range(4)}
K={('XY',0,0):1,('YX',0,0):-1}
def expY(p,q):
 return {('Y'*k,k*abs(p),k*abs(q)):(p+q)**k*pow(factorial(k),-1,5)%5 for k in range(5)}
W={'YXYXYYYX':1,'YXYYYXYX':-1,'YYXYXYYX':-1,'YYXYYXYX':1}
def omega(a):
 out=Counter()
 for (u,p,q),x in a.items():out[p,q]+=W.get(u,0)*x
 return {(p,q):y%5 for (p,q),y in out.items() if y%5}
U=mul(expY(-1,0),A,expY(0,1),K,Ai,expY(0,-1),Ai,expY(1,0))
V=[{(u,p,q):x for (u,p,q),x in U.items() if p+q==m} for m in range(5)]
single=scale(V[4],-1)
duo=plus(*(scale(mul(V[i],V[3-i]),-pow(i+1,-1,5)) for i in range(4)))
triple=plus(*(scale(mul(V[i],V[j],V[2-i-j]),-pow((i+1)*(i+j+2),-1,5)) for i in range(3) for j in range(3-i)))
assert omega(single)=={(1,3):2,(2,2):2}
assert omega(duo)=={(1,2):2}
assert omega(triple)=={}
if __name__=='__main__':
 for i,term in enumerate([single,duo,triple],1):print('m^'+str(i),omega(term))
 for n in range(1,4):
  for ids in product(range(5),repeat=n):
   if sum(ids)!=5-n:continue
   print(ids,omega(mul(*(V[i] for i in ids))))
