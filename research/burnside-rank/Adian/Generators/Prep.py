from Generate import *
import json
r=Sweep(625)
x=json.load(open('trid.json'))
O=[k for k,a,b,i in x]
posn={k:i for i,k in enumerate(O)}
R=[]; sparse=[]
for j,(k,a,b,i) in enumerate(x):
    y=[j]+[posn[int(t)]for t,h in a.items() for _ in range(h)if int(t)!=k]
    assert a[str(k)]==1 and all(i>j for i in y[1:])
    sparse.append(y)
    e=[int(t)for t,h in b.items() for _ in range(h)]
    c=Counter(n for m in e for n in (r.words[m]if m<10000 else [O[i]for i in sparse[m-10000]]))
    d=Counter(O[l]for l in y)
    c.subtract(d)
    more=[t for t,z in c.items()for _ in range(-z%5)]
    assert all(t in r.tree for t in more)
    c.update(more)
    assert all(z>=0 and z%5==0 for z in c.values())
    pad=[t for t,z in c.items()for _ in range(z//5)]
    R.append((e,more,pad))
if __name__=='__main__':
    print(sum(len(a)for a in sparse))
    print([(sum(len(a[i]) for a in R),max(len(a[i])for a in R))for i in range(3)])
    print('max',max(len(a[1])+5*len(a[2]) for a in R))
