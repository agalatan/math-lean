from Generate import *
def tri(r):
    ps={i:[v,{i:1}] for i,v in r.rows.items() if v}
    col={k:set()for k in range(2*r.m) if k not in r.tree}
    for i,(v,_) in ps.items():
        for k in v:col[k].add(i)
    choices=[]
    while ps:
        def score(k):
            s=col[k]
            if not s:return (1000000000,k)
            i=min(s,key=lambda j:(len(ps[j][0]),len(ps[j][1])))
            a,b=ps[i];return ((len(s)-1)*(len(a)-1)+len(b)//3,len(a)+len(b),k,i)
        _,__,k,i=min(score(k)for k in col)
        a,b=ps.pop(i)
        h=pow(a[k],-1,5)
        a,b=add({},a,h),add({},b,h)
        choices.append((k,a,b,i))
        b={10000+len(choices)-1:1}
        for t in a:col[t].discard(i)
        for t in list(col[k]):
            x,y=ps[t]
            z=add(x,a,-x[k])
            for j in z.keys()-x.keys():col[j].add(t)
            for j in x.keys()-z.keys():col[j].remove(t)
            if z:ps[t]=[z,add(y,b,-x[k])]
            else:del ps[t]
        del col[k]
    return choices
if __name__=="__main__":
 r=Sweep(625)
 x=tri(r)
 import json
 print(len(x),sum(len(b)for k,a,b,_ in x),sum(len(a)for k,a,b,_ in x),max(len(b)for k,a,b,_ in x))
 print([(k,len(a),len(b))for k,a,b,_ in x[-12:]])
 Path('trid.json').write_text(json.dumps(x))
