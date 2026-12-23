from Generate import *
import subprocess,json
def solve(r,rows,s):
    nums=sorted(set(range(2*r.m))-r.tree)
    idx={i:j for j,i in enumerate(nums)}
    def small(w):
        a=[idx[t] for t in w if t in idx]
        return " ".join(map(str,[len(a)]+a))
    pa,big=r.walk(0,s)
    assert not pa
    src=f'{len(nums)} {len(rows)}\n'+'\n'.join(small(r.words[i])for i in rows)+'\n'+small(big)+'\n'
    z=subprocess.run([sys.argv[1]],input=src,text=True,capture_output=True,check=True)
    label=z.stdout.splitlines()[0]
    if label.startswith("miss"):
        print(label)
        return
    e=[]
    for l in z.stdout.splitlines()[1:]:
        i,w=map(int,l.split())
        e.extend([rows[i]]*w)
    c=Counter(k for j in e for k in r.words[j])
    c.subtract(big)
    assert all(a%5==0 for a in c.values())
    print(label,'rho',len(big),'use',len(e),'unique',len(set(e)),'total',sum(c.values())+len(big),'min',min(c.values()),'max',max(c.values()),'pad',sum(c.values())//5)
    return [e,dict(c)]
if __name__=="__main__":
    r=Sweep(3125)
    sol=solve(r,list(r.words),rho)
    Path("bigres.json").write_text(json.dumps(sol))
