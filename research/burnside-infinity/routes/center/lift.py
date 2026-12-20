"""Generate a finite list of fifth roots matching W through class 22.

All calculations use exact integers. The output is a straight-line program.
The product remains different from W in the free group.
"""
from ast import literal_eval
from collections import Counter
from functools import lru_cache as memo
from itertools import permutations, product
from math import comb, factorial, prod
from pathlib import Path
from direct import roots,read
from repair import lynd,lie,add,sy,target
if not __debug__:raise RuntimeError('Assertions required')
# A node is a group word, encoded by an integer. Inversion negates the index.
# Node zero is the identity. Nodes 1 and 2 are the letters a and b.
nodes=['1','a','b']
@memo(None)
def node(kind,i,j):
 nodes.append(f'{kind} {i} {j}')
 return len(nodes)-1
def mul(*vs):
 v=0
 for h in vs:
  if v==0 or v==-h:v=h if v==0 else 0
  elif h:v=node('mul',v,h)
 return v
def comm(i,j):return node('comm',i,j)
def power(i,n):return (1 if n>=0 else -1)*(node('pow',i,abs(n)) if abs(n)>1 else i if n else 0)
def word(s):
 if not s:return 0
 if len(s)==1:return {'a':1,'b':2,'A':-1,'B':-2}[s]
 k=len(s)//2
 return mul(word(s[:k]),word(s[k:]))
def eng(v,s):
 for x in s:v=comm(v,word(x.lower()))
 return v
def bracket(t):
 if isinstance(t,str):return word(t.lower())
 return comm(bracket(t[0]),bracket(t[1]))
U=eng(2,'ABBABABB')
def qroots(inputs,z):
 # Q_0=(h^{-1})^5 (hz)^5; Q_{i+1}=(Q_i at missing slot i)^{-1} Q_i.
 def step(v,k):
  if k==0:
   h=mul(*v)
   return [-h,mul(h,z)]
  a=step(v[:k-1]+[0]+v[k:],k-1)
  return [-i for i in a[::-1]]+step(v,k-1)
 return step(inputs,4)
@memo(None)
def integral(t):
 # Coefficient in sum_{j=0}^4 h^j after requiring all four slots once.
 out=Counter()
 for pi in permutations(range(4)):
  desc=sum(x>y for x,y in zip(pi,pi[1:]))
  for seq in product(*[lie(lynd(t[i])).items() for i in pi]):
   out[''.join(s for s,c in seq)]+=comb(8-desc,5)*prod(c for s,c in seq)
 return {k:x for k,x in out.items() if x}
def mult(t):return prod(factorial(k) for k in Counter(t).values())
def compile_roots():
 p=[word(x) for x in roots]
 D=target('BABBABABB')
 assert all((len(s),s.count('B'))==(13,6) for s in D)
 data=literal_eval(read('rows.txt'))
 assert len(data)==1350
 for (l,t,r),c in data.items():
  assert not r and len(t)==4 and len(l+''.join(t))==13 and set(l+''.join(t))<=set('AB')
  assert (l+''.join(t)).count('B')==6
  m=mult(t)
  v=(c*pow(m,-1,5)+2)%5-2
  I=integral(t)
  check=dict(I);add(check,sy(t),-m,False)
  assert all(x%5==0 for x in check.values())
  add(D,{l+k:y for k,y in I.items()},-v,False)
  g=power(eng(U,l),v)
  p+=qroots([bracket(lynd(x)) for x in t],g)
 assert all(x%5==0 for x in D.values())
 print('Polarizations:',len(data),'integer corrections:',len(D))
 # All remaining terms have degree 22, so a single fifth power suffices.
 p.append(mul(*(power(eng(U,l),v//5) for l,v in sorted(D.items()))))
 out=[]
 for x in p:
  if not x:continue
  if out and x==-out[-1]:out.pop()
  else:out.append(x)
 return out
if __name__=='__main__':
 p=compile_roots()
 # Use W as the final target, provided independently by direct.py.
 T=word(read('a-x34.txt'))
 text='\n'.join(nodes)+f'\ntarget {T}\n'+'\n'.join(f'root {i}' for i in p)+'\n'
 Path('product.txt').write_text(text)
 print('Group nodes:',len(nodes),'fifth powers after adjacent cancellation:',len(p))
