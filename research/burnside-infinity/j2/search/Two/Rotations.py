from pathlib import Path
w=Path('../J2.txt').read_text().strip()
def cyclic(s):
 t=[]
 for c in s:
  if t and t[-1]==c.swapcase():t.pop()
  else:t.append(c)
 while t and t[0]==t[-1].swapcase():t=t[1:-1]
 return ''.join(t)
def rot(w,i):return w[i:]+w[:i]
for i in range(len(w)):
 for j in range(i,len(w)):
  t=cyclic(rot(w,i)+rot(w,j))
  assert t
  print(i,j,t)
