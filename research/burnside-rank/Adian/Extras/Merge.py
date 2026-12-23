target=val("0000022030100")
e=val("0000000000001")
assert e in C and inside(e,Delta)
assert T(target)==e and project(target)==val("0000022000000")
print("retained intersections 1 1 1, all 150 signed increments checked")
print("fixed discrepancy",digits(target),"projected",digits(project(target)))
U=[rref(map(project,G))for G in A]
for Y in U:assert not inside(project(target),Y)
pairs=[]
for i,j in combinations(range(6),2):
 if inside(project(target),rref(U[i]+U[j])):pairs.append((i,j))
print("possible pairs",*(digits(p)for p in pairs))
for s in range(5):
 for c in range(5):
  G=C+B[5][(3-s)%5]+sum([B[d][(s*d+c)%5] for d in range(5)],[])
  Y=rref(G)
  assert len(Y)==11 and inside(target,Y)==(s==3)
 print("slope",s,"rank",len(Y),"survives" if inside(target,Y) else "excluded")
for i,j in combinations(range(5),2):
 for u,v in product(range(5),repeat=2):
  assert inside(target,rref(C+B[i][u]+B[j][v]))==((v-u-3*(j-i))%5==0)
print("250 pairs of finite lifted directions checked")
for i in range(5):
 for u,v in product(range(5),repeat=2):
  assert inside(target,rref(C+B[i][u]+B[5][v]))==(v==0)
print("125 pairs with direction 5 checked")
cost={}
for line in file:
 word,s=line.split()
 v=project(val(s))
 if any(v):
  for k in (1,4):cost.setdefault(mult(k,v),len(word))
S=[span(G)for G in U]
net=[mult(k,project(target))for k in (1,2)]
for n in (6,7,8,9):
 allowed={x for x,v in cost.items()if v<=n}
 twice={add(x,y) for x in allowed for y in allowed}
 def count(y):
  if y in allowed:return 1
  if y in twice:return 2
  if any(add(y,x,-1) in twice for x in allowed):return 3
  if any(add(y,x,-1) in twice for x in twice):return 4
  assert not inside(y,rref(allowed))
  return '-'
 print("cost cutoff",n,len(allowed),*(count(y) for y in net))
for i,j in pairs:
 def cheap(y):
  return [(cost.get(x,10),cost.get(add(y,x,-1),10)) for x in S[i]if add(y,x,-1)in S[j]]
 print("two occurrences",i,j,*(sorted(cheap(y)) for y in net))
W=rref(Delta+C)
G=rref(C+B[5][0]+sum([B[d][(3*d)%5] for d in range(5)],[]))
assert len(W)==9 and len(G)==11 and len(rref(W+G))==13 and inside(target,G)
assert all(inside(dot(x,L),C)for x in Delta for L in lin)
for i in range(6):
 assert len(rref(C+[dot(x,lin[int(i!=5)])for x in A[i]]))==9
assert inside(dot(target,lin[1]),C) and not inside(dot(target,lin[0]),C)
print("moment space dimensions",len(W)-len(C),len(G)-len(C))
