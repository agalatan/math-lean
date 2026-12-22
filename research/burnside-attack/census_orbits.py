"""Group the census of census2.py into conjugacy classes of Gamma_R and join classes related by a known
automorphism of G~ (Phi, the reflection, the scaling, psi_f).  The number of groups is an upper bound for the
number of automorphism classes among the census elements (the search for relations is one step deep, then closed
by union-find over everything met)."""
import sys, time
from twisted import *
from autos import *
rows=[l.split() for l in open(sys.argv[1])]
maxlen=int(sys.argv[2])
rows=[r for r in rows if int(r[0])<=maxlen]
gens=[PHI,REFLECT,SCALE2,psi('abA'),psi('babA'),compose(PHI,compose(psi('abA'),power_of(PHI,19)))]
parent={}
def find(x):
    while parent[x]!=x:
        parent[x]=parent[parent[x]]; x=parent[x]
    return x
def union(x,y):
    for z in (x,y): parent.setdefault(z,z)
    parent[find(x)]=find(y)
key={}; t=time.time(); frontier=[]
for r in rows:
    x=(ev(r[4]),int(r[3]))
    c=gamma_canonical(x); key[tuple(r)]=c
    if c not in parent: parent[c]=c; frontier.append(c)
print('census elements',len(rows),'conjugacy classes',len(frontier),round(time.time()-t),'s',flush=True)
depth_=int(sys.argv[3]) if len(sys.argv)>3 else 1
for d in range(depth_):
    new=[]
    for c in frontier:
        for g in gens:
            y=gamma_canonical(g(c))
            if y not in parent: parent[y]=y; new.append(y)
            union(c,y)
    frontier=new
    print('round',d+1,'classes met',len(parent),'new',len(new),round(time.time()-t),'s',flush=True)
groups={}
for r in rows: groups.setdefault(find(key[tuple(r)]),[]).append(r)
print('groups among the census:',len(groups))
for g,rs in sorted(groups.items(),key=lambda t:(min(int(r[0]) for r in t[1]))):
    rs.sort(key=lambda r:int(r[0]))
    print(len(rs),'shortest:',rs[0][0],rs[0][1],'point',rs[0][2],'k',rs[0][3],'w',rs[0][4],'cent 5^'+rs[0][5],' lengths',sorted(set(int(r[0]) for r in rs))[:8])
