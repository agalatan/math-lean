# codex-2f29. Three independent sets of coordinates, including the target.
from pathlib import Path
from collections import Counter
import csv, sys
base=Path(__file__).resolve().parent
def read(s):return tuple(map(int,s))
def rank(A):
 piv={}
 for a in A:
  for i,t in enumerate(a):
   if not a[i]:continue
   if i not in piv:
    piv[i]=tuple(x*pow(a[i],-1,5)%5 for x in a)
    break
   a=tuple((x-a[i]*y)%5 for x,y in zip(a,piv[i]))
 return len(piv)
lines=(base/'../Checks55/Four.expected').read_text().splitlines()
M={s.split()[0]:read(s.split()[1]) for s in lines if len(s.split())==2 and len(s.split()[0])==9 and set(s.split()[0])<={'a','b'}}
names={s[0]:s.split()[2:] for s in lines if len(s.split())>2 and s[1]==' ' and s[0] in 'ABCDEFGHIJ'}
assert sorted(w for row in names.values() for w in row)==sorted(M)
tab=list(csv.DictReader((base/'../Positive9/Classes.csv').open()))
C={r['root']:read(r['residual']) for r in tab}
translate={i:next(r['line'] for r in tab if r['root']==names[i][0]) for i in names}
for i in names:
 assert all(translate[i]==r['line'] for r in tab if r['root'] in names[i])
P={w:read(v)for w,v in map(str.split,open(sys.argv[1]))}
assert len(P)==57 and len(M)==24
assert set(C)==set(M)=={w for w in P if any(P[w]) and w!='UV'}
M['UV']=read('231132')
C['UV']=read('324203')
assert all(rank([X[w] for w in M])==6 for X in (C,M,P))
assert rank([C[w]+M[w]+P[w] for w in M])==6
print('Three bases verified. Lines from Four to Classes:',translate)
X={i:M[row[0]] for i,row in names.items()}
n=Counter()
minimal=[]
rows=[]
for mask in range(1024):
 ss=''.join(i for j,i in enumerate(sorted(X)) if mask>>j&1)
 v=[X[i] for i in ss]
 r=rank(v)
 same=rank(v+[M['UV']])==r
 n[r,same]+=1
 if same and not any(set(t)<=set(ss) for t in minimal):minimal.append(ss)
 rows.append((ss,40-r,int(same)))
print('rank, equal, count:',sorted(n.items()))
print('Minimal forcing sets by size:',sorted(Counter(map(len,minimal)).items()))
print('Minimum:',[s for s in minimal if len(s)==4])
with open(sys.argv[2],'w') as f:
 w=csv.writer(f,lineterminator='\n')
 w.writerow(['lines_Four','log5_order','equal_in_nilpotent_quotients'])
 w.writerows(rows)
