from gen125 import *
def full():
    start=[]
    for i,word in enumerate(('x','y','xy','xyy','xxy','xxxy','xyyy','xxyy','xxyxyyyy')):
        for u in range(125):
            v,out=walk(u,word*5)
            assert v==u
            start.append(out)
    start.extend(walk(0,marks[k])[1] for k in (0,2,3,4))
    return start
start=full()
def gauss():
    piv={}
    def insert(n,d):
        e={n:1}
        while d:
            k=min(d)
            if k not in piv:
                inv=pow(d[k],-1,5)
                piv[k]=add({},d,inv),add({},e,inv)
                return
            row,f=piv[k]
            e=add(e,f,-d[k])
            d=add(d,row,-d[k])
    for n,r in enumerate(start):
        insert(n,trim(Counter(i for i in r if i in unknown)))
    assert len(piv)==126
    return piv
def expand(piv,tri=True):
    out=[]
    for i in range(250):
        if i not in piv:
            out.append((i,[],[i],[]))
            continue
        d,e=piv[i]
        e=e.copy()
        d=d.copy()
        if not tri:
            for j in range(i+1,250):
                if j in d:
                    r,f=piv[j]
                    e=add(e,f,-d[j])
                    d=add(d,r,-d[j])
        eq=[u for u,b in e.items() for _ in range(b)]
        row=Counter(x for k in eq for x in start[k])
        row[i]-=1
        skip=[k for k,v in row.items() for _ in range(-v%5)]
        assert all(k>i or k in zeros for k in skip)
        row.update(skip)
        pad=[k for k,v in row.items() for _ in range(v//5)]
        assert all(v>=0 and v%5==0 for v in row.values())
        out.append((i,eq,skip,pad))
    return out
if __name__=="__main__":
    piv=gauss()
    for flag in [True,False]:
        out=expand(piv,flag)
        print([(sum(len(r[i]) for r in out), max(len(r[i]) for r in out)) for i in range(1,4)])
