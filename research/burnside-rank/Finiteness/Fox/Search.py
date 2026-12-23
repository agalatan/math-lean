from Dual import problem,targets
import numpy as np
from scipy import sparse,optimize
import json,sys,os
name,style=sys.argv[1:3]
degree,rad,cap = map(int,sys.argv[3:6])
assert degree==4 and cap==5 and style in ('primitive','count','length') and name in ('plus','minus')
assert 0<=rad<=6
ids,t,A,b=problem(name,degree,rad,cap)
if style=='primitive': b[:]=1
if style=='count':
    # Normalize integer prices to 10 for one factor: 5 copies of length one or 2 of length two.
    b = 10//(cap//(b//5))
print(name,style,A.shape,flush=True)
supp=np.flatnonzero(t)
if len(sys.argv)>6:
    base=set(int(v) for v in json.load(open(sys.argv[6]))[-1])
    supp=np.array([i for i in range(len(t)) if t[i] or ids[i] in base])
best=0
for it in range(12 if len(sys.argv)>6 else 25):
    sel=A[:,supp]
    chosen=np.flatnonzero(sel.getnnz(axis=1)>0)
    if len(sys.argv)>6:
        rows={}
        for i in chosen:
            a0,a1=sel.indptr[i:i+2]
            key=sel.indices[a0:a1].tobytes(),sel.data[a0:a1].tobytes()
            if key not in rows or b[i]<b[rows[key]]: rows[key]=i
        chosen=np.array(list(rows.values()))
    sub=sel[chosen]
    res=optimize.linprog(-t[supp],A_ub=sparse.vstack([sub,-sub]),b_ub=np.r_[b[chosen],b[chosen]],bounds=(-100,100),method='highs-ipm',options={'time_limit':65})
    if not res.success: print(res.message);break
    z=np.rint(res.x*10**6).astype(np.int64)
    x=np.zeros(len(t),dtype=np.int64)
    x[supp]=z
    den=max(10**6,((abs(A@x)+b-1)//b).max())
    if style=='count':den*=10
    val=int(t@x)
    print(it,sub.shape, val/den,flush=True)
    if val/den>best:
        best=val/den
        json.dump([name,degree,rad,cap,style,int(den),int(val),{str(ids[k]):int(x[k]) for k in np.flatnonzero(x)}],open(f"w-{name}-{style}-{degree}-{rad}-{cap}.json","w"))
    if style=='primitive' and val>den*55:break
    dual=res.ineqlin.marginals
    err=abs((dual[:len(chosen)]-dual[len(chosen):])@A[chosen])
    err[supp]=0
    add=np.flatnonzero(err>1e-6)
    if not len(add):break
    supp=np.r_[supp,add[np.argsort(-err[add])[:510]]]
