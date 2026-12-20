"""Generate and validate the parameter lists for the degree-12 verifier."""
from Moments import *
from pathlib import Path
assert __debug__
with open("First.csv") as f: leads={r["catalogue_id"]:r for r in csv.DictReader(f)}
L.target={'':1}
assert solve(range(6),5)==({},[])
line1=1
six=tuple(range(6))
other=(0,2,3,4,5)
# Independent support checks, irrespective of the literal word.
for J in combinations(six,3):
 assert not solve(J,6)[1]
for J in combinations(six,2):
 assert not solve(J,7)[1]
for J in combinations(six,5):
 v=projections(J,False)
 for t in 'CDEFHJ':assert len(v[t])==1
 assert all(sum(x!=0 for x in a)>=5 for a in v['CC'] if any(a))
 assert all(sum(x!=0 for x in a)>=4 for a in v['CCC'] if any(a))
 # For 250 and 251, one line other than 1 could carry a triple.
 # Its three degree-nine quadratic moments must vanish independently.
 if 1 in J:
    base={}
    for i in J:
        for t in (tags[9] if i==1 else deg5):
            insert(column(i,t),base)
    for i in J:
        if i==1:continue
        space=base.copy()
        for t in ('DD','DE','EE'):insert(column(i,t),space)
        assert len(space)==len(base)+3
for J in [six]:
 v=projections(J,False)
 for t in 'CDEFHJ':assert sum(sum(a)%5==0 for a in v[t])==1
 for t in ('CC','CCC'):assert all(sum(x!=0 for x in a)>=2 for a in v[t] if any(a))
# A triple with first three scalar moments zero has only one label.
assert all(len(z)==1 for n,z in options[(0,0,0)])
def pack(lines,cells):
 return [bs[j] if j in s else -1 for i,(n,s,bs) in zip(lines,cells)
         for a in range(5) for j in [(a+3*(i%5))%5]]
def export(key,lines,budget):
 plans=set()
 for cells in configs(lines,None,None,budget):
    plans.add(tuple(pack(lines,cells)))
 return sorted(plans)
with open("Results.csv","w") as out, open("Plans.txt","w") as pl:
 writer=csv.writer(out,lineterminator='\n')
 writer.writerow('id criterion degree_Z degree_mod5 visible9 test9 lower_bound left right'.split())
 counts=Counter()
 for r in rows:
    k=r['catalogue_id'];lean=int(bool(r['lean_finiteness_criterion']))
    m=leads[k];d=int(m['mod5_degree'])
    p=get(r)
    q=ints(word(r));t=tuple(p[t] for t in 'CDEFHJ')
    assert (q==t)==(q[:3]==t[:3])
    assert min((n for n in range(1,10) if part(n)),default=10)==min(d,10)
    if d>9:
        assert not any(p.values()) and not any(q) and int(m['integer_degree'])<=9
        n=0;limit=1
    else:
        assert all(any(solve((i,),j) is None for j in range(6,10)) for i in other)
        n,fitdata=one_line(p,5)
        assert 2<=n<=5 and fitdata
        if n==5:assert pairs() is None
        if t!=q:assert p['C']!=0
        limit=n+int(t!=q)
    bound=12
    if d>=9:
        assert not any(q)
        if int(k) not in [223,228,284,295,1855,1861,1894,1902]:bound=13
    if d==6:
        if k in ['250','251']:
            assert tuple(p[a] for a in ('C','CC','CCC'))==(1,0,4)
            assert {(z,b) for n,z,b in opts[(1,0,4)] if n<=3}=={((2,3),(0,0,4,1,0))}
        # Up to eleven visible factors on the five directions omitting 1.
        assert len(projections(other,False)['C'])==1
        for plan in export(k,other,11):
            print(k,11,5,*plan,file=pl);counts['five11']+=1
        # Twelve total factors must all be visible.
        v=projections(other,False)
        assert all({sum(a)%5 for a in v[tag]}=={0} for tag in 'CDEFHJ')
        if q!=t:
            bound=13
            if not any(q):
                assert k=='29'
                for plan in export(k,other,12):
                    print(k,12,5,*plan,file=pl);counts['five12']+=1
            for cells in configs(six,r,q,12):
                print(k,12,6,*pack(six,cells),file=pl);counts['six12']+=1
        elif not any(nr==2 for nr,s in options[tuple(p[a] for a in ('C','CC','CCC'))]):
            assert k not in ['250','251']
            bound=13
    counts[(lean,limit,bound)]+=1
    writer.writerow([k,lean,m['integer_degree'],d,n,limit,bound,r['left_ab'],r['right_ab']])
 print(counts)
