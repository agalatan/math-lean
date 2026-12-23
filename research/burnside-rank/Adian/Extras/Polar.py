import json,numpy as np, itertools,sys
from pathlib import Path
repo=str(Path(sys.argv[1])/'research')+'/'
assert __debug__
T=np.loadtxt(sys.argv[2],dtype=int).reshape(3125,4)

def inv(w):return w[::-1].swapcase()
def comm(a,b):return inv(a)+inv(b)+a+b
def signature(words,tests):
    cache={}
    def table(w):
        if not w in cache:
            states=np.arange(3125);d=np.zeros(3125,dtype=int)
            for c in w:
                for _ in range(1 if c in 'ab' else 4):
                    i=0 if c.lower()=='a' else 2
                    d+=T[states,i+1]
                    states=T[states,i]
            cache[w]=list(zip(states.tolist(),(d%5).tolist()))
        return cache[w]
    def make(x,y):
        d={'a':table(x),'b':table(y),'A':table(inv(x)),'B':table(inv(y))}
        def val(s):
            i=j=0
            for c in s:i,k=d[c][i];j+=k
            assert not i
            return j%5
        return [val(s) for s in words]
    return np.array([make(x,y) for x,y in tests]).T
def red(a):
    rows=a.copy()
    k=0
    for j in range(rows.shape[1]):
        p=np.flatnonzero(rows[k:,j])
        if not len(p):continue
        rows[[k,k+p[0]]]=rows[[k+p[0],k]]
        rows[k]*=pow(int(rows[k,j]),-1,5)
        rows[k]%=5
        mask=np.flatnonzero(rows[:,j]); mask=mask[mask!=k]
        rows[mask]=(rows[mask]-rows[mask,j,None]*rows[k])%5
        k+=1
    return rows[:k]
def reduce(v,b):
    if not len(b):return v
    cols=np.argmax(b!=0,axis=1)
    return (v-v[...,cols]@b)%5
# The 24 fixed substitutions used in the polarized measurements.
samples=[('abbA', 'bBBB'), ('baaabB', 'AbAbBbAb'), ('bbAABa', 'bAAb'), ('BABab', 'baBBaAa'),
 ('bBAbBbBa', 'bAAaB'), ('AabaaA', 'bAABAabb'), ('bba', 'ABAAa'), ('ABabAbbBB', 'baa'),
 ('AaAAabA', 'aabbaBb'), ('AbBBaA', 'AAB'), ('abAb', 'bbABa'), ('bba', 'aba'),
 ('aAabBaA', 'BaBbbb'), ('ABaBAaaB', 'aAaAABAbA'), ('baabAA', 'BBBbbB'),
 ('bbABb', 'bbabA'), ('bBBBA', 'BBA'), ('BBaBA', 'Bbabab'), ('BAaBBABb', 'aabBbA'),
 ('aaBbabBb', 'BbbbbA'), ('aBAa', 'Aaa'), ('bBAaBAAb', 'bAbB'), ('BaAAbbBB', 'bbAaaaBa'),
 ('BBaBBA', 'BAaaBAA')]
sys.path.insert(0,repo+'burnside-star/rank');import Three as tt
R=json.load(open(repo+'burnside-pentagon/hww.json')); rel={tuple(l):r for l,r in R}
wt=[0,1,1]
for n in range(3,35):
    ((j,i),)=[p for p,v in rel.items() if v==[n]]
    wt.append(wt[j]+wt[i])
assert min(wt[15:])==7
for (j,i),tail in rel.items():
    for k in tail:
        if k<=12:
            assert wt[k]>=wt[i]+wt[j]
            assert i<4 or (j,i,k)==(5,4,12)
def relation_panel(a,b,mul,inv,unit,central):
    def bracket(v,w):return mul(mul(inv(v),inv(w)),mul(v,w))
    g=[unit,a,b]
    for i in range(3,35):
        ((j,k),)=[p for p,v in rel.items() if v==[i]]
        g.append(bracket(g[j],g[k]))
    results=[]
    for j in range(1,35):
        v=g[j]
        for _ in range(4):v=mul(v,g[j])
        results.append(central(v))
        for i in range(1,j):
            rhs=unit
            for k in rel.get((j,i),[]):rhs=mul(rhs,g[k])
            results.append(central(mul(bracket(g[j],g[i]),inv(rhs))))
    return np.array(results)
def aff(sign=0):
    def fromword(w):
        return np.array([[(z*5+(i-u)%5,h[i],*t[i][:3])for i in range(5)]for z,(u,h,t) in enumerate(tt.action(w))]).reshape(-1,5)
    id=fromword('')
    def mul(v,w):
        w=w[v[:,0]]
        k=v[:,1]
        z=v+w
        z[:,3]+=k*w[:,2]
        z[:,4]+=k*w[:,3]+k*(k-1)//2*w[:,2]
        z%=5
        z[:,0]=w[:,0]
        return z
    def iv(v):
        w=mul(v,v);z=mul(w,w)
        assert np.array_equal(mul(v,z),id)
        return z
    def ct(v):
        assert np.array_equal(v[:,:4],id[:,:4])
        z=v[:,4].reshape(-1,5)
        assert np.all(z==z[:,0:1])
        return z[:,0]
    return relation_panel(fromword('aA'[sign]),fromword('bB'[sign]),mul,iv,id,ct)
def sh():
    def fromword(w):
        pos=np.arange(3125);d=np.zeros(3125,dtype=int)
        for c in w:
            for _ in range(1 if c in 'ab' else 4):
                i=0 if c.lower()=='a' else 2
                d+=T[pos,i+1]
                pos=T[pos,i]
        return np.stack((pos,d%5),axis=-1)
    def mul(v,w):
        p=w[v[:,0]].copy();p[:,1]=(p[:,1]+v[:,1])%5;return p
    def iv(v):
        w=v.copy();w[v[:,0],0]=id[:,0];w[v[:,0],1]=(-v[:,1])%5;return w
    id=fromword('')
    def ct(v):
        assert np.array_equal(v[:,0],id[:,0])
        assert np.all(v[:,1]==v[0,1])
        return v[0,1]
    return np.array([relation_panel(fromword(a),fromword(b),mul,iv,id,ct) for a,b in tests]).T
dirs=["a"+"b"*i for i in range(5)]+["b"]
tests=samples+[(inv(x),inv(y)) for x,y in samples]
if __name__=='__main__':
    A=aff();print('affine inversion',np.array_equal(A,aff(1)))
    print('affine',A.shape,len(red(A)),flush=True)
    M=sh(); M=(M[:,:24]+M[:,24:])%5
    print('both',len(red(M)),len(red(np.column_stack((M,A)))),flush=True)
    assert len(red(M))==len(red(np.column_stack((M,A))))==11 and len(red(A))==8 and np.array_equal(A,aff(1))
    g=['','a','b']
    for i in range(3,15):
        ((j,k),)=[p for p,v in rel.items() if v==[i]]
        g.append(comm(g[j],g[k]))
    terms=['']+g[4:]+[x+y for x,y in itertools.combinations_with_replacement(g[4:],2)]
    J=signature([tt.J2]+[(d+t)*5 for d in dirs for t in terms],tests)
    J=(J[:,:24]+J[:,24:])%5;d=J[1:].reshape(6,len(terms),24)
    assert not reduce(J[0],red(d[5])).any()
    assert all(len(red(q))==4 for q in d)
    for i,j in itertools.combinations(range(6),2):
        H=red(d[[i,j]].reshape(-1,24))
        assert len(H)==8 and bool(reduce(J[0],H).any())==(j!=5)
    print('six direction ranks 4; each pair rank 8; target isolated to b')
    # Use Three's root normalization to test every multiset of three
    # (direction, area) locations independently in each affine action.
    cc,dd=tt.leading(tt.J2)
    goal=[(cc[i],sum(dd[i])%5,tt.moments(dd[i])[0])for i in range(12)]
    locations=list(itertools.product(tt.SLOPES,range(5)))
    unit={(0,0,0)};options={}
    for t,h in locations:
        for z,(u,k,v)in enumerate(tt.action(t)):
            if not u:
                options[t,h,z]=unit
                continue
            m1,m2=tt.moments(tt.sub(k,tt.JETS[0][z][1],-h))
            v0=-m1*pow(u,-1,5)%5;v1=-(m2+u*u*v0)*pow(2*u,-1,5)%5
            options[t,h,z]={tt.scale((1,v0,v1),s) for s in range(5)}
    survivors=[]
    for p in itertools.combinations_with_replacement(locations,3):
        for z,target in enumerate(goal):
            s,t,w=[options[x,h,z]for x,h in p]
            if not any(tt.sub(tt.sub(target,a),b) in w for a in s for b in t):break
        else:survivors.append(p)
    assert len(survivors)==280
    assert all(len({h for t,h in ps if t=='b'})>=2 for ps in survivors)
    print('triples surviving',len(survivors),'of 4960')
    tt.check(tt.J2,tt.kernel())
