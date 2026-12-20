from Lower import *
F,H,J=K['F'],K['H'],K['J']
K.update({'K':bracket(A,F),'L':bracket(A,H),'M':bracket(A,J),'N':bracket(B,F),'O':bracket(B,H),'P':bracket(B,J),'Q':{'aaaaa':1},'R':{'bbbbb':1}})
deg5=list('KLMNOPQR')
opts=defaultdict(set)
for n in (2,3,4):
 for roots in combinations_with_replacement(product(range(5),range(1,5)),n):
  if sum(l for c,l in roots)%5: continue
  moments=tuple(sum(l*c**j for c,l in roots)%5 for j in (1,2,3))
  opts[moments].add((n,tuple(sorted({c for c,l in roots})),sum(l*c**4 for c,l in roots)%5))
def paths(lines):
 v=projections(lines,False)
 nmax=12-2*(len(lines)-1)
 for moments in product(v['C'],v['CC'],v['CCC']):
  choices=[[(n,z,p) for n,z,p in opts[m] if n<=nmax] for m in zip(*moments)]
  if sum(min((n for n,z,p in o),default=100) for o in choices)>12:continue
  for cells in product(*choices):
   if sum(n for n,labels,t in cells)==12:yield cells,moments[0]

def linear(lines,keys):
 space={}
 for k in lines:
  for t in keys:insert(column(k,t),space)
 def reduce(vec):
  result={}
  q=eliminate(vec,space)
  while q:
   j=min(q)
   result[j]=q.pop(j)
   q=eliminate(q,space)
  return result
 return reduce
def vectorize(lines,keys,keep):
 red=linear(lines,keys)
 ht={}
 dest=red(part(9))
 for i in lines:
  for tag in keep:ht[i,tag]=red(column(i,tag))
 grid={}
 for key,col in ht.items():
  insert(col,grid)
 insert(dest,grid)
 basis=sorted(grid)
 cv=lambda v:tuple(v.get(k,0) for k in basis)
 return cv(dest),{k:cv(c) for k,c in ht.items()}
def fast(lines):
 keys=deg5+['CF','CH','CJ','DD','DE','EE']
 dest,ht=vectorize(lines,keys,['CCD','CCE','CCCC'])
 v=projections(lines,False)
 print('dim',len(dest),'D',len(v['D']),'CD',len(v['CD']),flush=True)
 counts=Counter()
 passes=[]
 def check(cells):
  s=Counter(dict(enumerate(dest)))
  ps={}
  for i,(_,z,p) in zip(lines,cells):
   for j,x in enumerate(ht[i,'CCCC']):s[j]-=p*x
   if len(z)>=3:
    for t in ['CCD','CCE']:insert(reduced(dict(enumerate(ht[i,t]))),ps)
  sol=[]
  for t in ['D','E']:
   choices=[]
   for vals,mixed in product(v[t],v['C'+t]):
    if any(len(z)==1 and (m-z[0]*val)%5 for (_,z,_),m,val in zip(cells,mixed,vals)):continue
    rhs=[0]*len(dest)
    for i,(_,z,_),m,val in zip(lines,cells,mixed,vals):
     if len(z)>2:continue
     value=(z[0]+z[-1])*m-z[0]*z[-1]*val
     for j,x in enumerate(ht[i,'CC'+t]):rhs[j]+=x*value
    choices.append(tuple(x%5 for x in rhs))
   if not choices:return False
   sol.append(set(choices))
  for d,e in product(*sol):
   if not eliminate(reduced({i:s[i]-d[i]-e[i] for i in range(len(dest))}),ps):return True
  return False
 cache={}
 for cells,m1 in paths(lines):
  key=tuple((z,p) for n,z,p in cells)
  if key not in cache:cache[key]=check(cells)
  if cache[key]:passes.append((cells,m1));counts[tuple(len(z) for n,z,p in cells)]+=1
 print('passed',len(passes),counts,flush=True)
 return passes

def narrow(lines):
 passes=fast(lines)
 dest,ht=vectorize(lines,deg5,['CCD','CCE','CCCC','DD','DE','EE','CF','CH','CJ'])
 print('dimension',len(dest),flush=True)
 v=projections(lines,False)
 print('F',len(v['F']))
 for cells,vecM in passes:
  assert all(n==2 or len(z)>2 for n,z,p in cells)
  ps={}
  def sub(vec,i,t,a):
   for j,x in enumerate(ht[i,t]):vec[j]-=a*x
  def add(i,t):insert(reduced(dict(enumerate(ht[i,t]))),ps)
  s=Counter(dict(enumerate(dest)))
  for i,(_,z,p) in zip(lines,cells):
   sub(s,i,'CCCC',p)
   if len(z)>=2:
    for t in ['CF','CH','CJ']:add(i,t)
   if len(z)>2:
    for t in ['DD','DE','EE','CCD','CCE']:add(i,t)
  for t in ['F','H','J']:
   x=next(iter(v[t]))
   assert all(len({(a-b)%5 for a,b in zip(w,x)})==1 for w in v[t])
   for i,(_,z,_),m in zip(lines,cells,x):
    if len(z)==1:sub(s,i,'C'+t,z[0]*m)
   if len(v[t])>1:
    row=Counter()
    for i,(_,z,_) in zip(lines,cells):
     if len(z)==1:sub(row,i,'C'+t,z[0])
    insert(reduced(row),ps)
  for d,e in product(v['D'],v['E']):
   cds=[cd for cd in v['CD'] if all(len(z)>1 or (c-z[0]*a)%5==0 for (_,z,_),a,c in zip(cells,d,cd))]
   ces=[ce for ce in v['CE'] if all(len(z)>1 or (c-z[0]*a)%5==0 for (_,z,_),a,c in zip(cells,e,ce))]
   if not cds or not ces:continue
   cd,ce=cds[0],ces[0]
   if any(len(z)==1 and ((c-z[0]*a)%5 or (f-z[0]*b)%5) for (_,z,_),a,b,c,f in zip(cells,d,e,cd,ce)):continue
   q=s.copy();space=ps.copy()
   for i,(_,z,_),a,b,c,f in zip(lines,cells,d,e,cd,ce):
    if len(z)>2:continue
    r,t=z[0],z[-1]
    sub(q,i,'CCD',(r+t)*c-r*t*a)
    sub(q,i,'CCE',(r+t)*f-r*t*b)
    if len(z)==1:
     v1=Counter();sub(v1,i,'DD',2*a);sub(v1,i,'DE',b);insert(reduced(v1),space)
     v2=Counter();sub(v2,i,'DE',a);sub(v2,i,'EE',2*b);insert(reduced(v2),space)
    else:
     m1=vecM[list(lines).index(i)]
     inv=pow(m1,-1,5)
     sub(q,i,'DD',(2*c-(r+t)*a)*a*inv)
     sub(q,i,'DE',(c*b+f*a-(r+t)*a*b)*inv)
     sub(q,i,'EE',(2*f-(r+t)*b)*b*inv)
   for side,basis in enumerate([cds,ces]):
    for t in basis[1:]:
     vv=Counter()
     for idx,(i,(_,z,_),a,b,c0,c1) in enumerate(zip(lines,cells,d,e,basis[0],t)):
      if len(z)!=2: continue
      r,t1=z
      h=c1-c0
      sub(vv,i,'CCE' if side else 'CCD',(r+t1)*h)
      inv=pow(vecM[idx],-1,5)
      sub(vv,i,'EE' if side else 'DD',2*(b if side else a)*h*inv)
      sub(vv,i,'DE',(a if side else b)*h*inv)
     insert(reduced(vv),space)
   if not eliminate(reduced(q),space):
    print('survivor',cells,d,e,cd,ce,flush=True)
    return True
 print('none')
for lines in [tuple(range(6))]+list(combinations(range(6),5)):
 assert not narrow(lines)
