"""Private point check for the subgroup over UT_3(F_5)."""
def inv(w):
    return [-c for c in w[::-1]]

def reduced(w):
    out=[]
    for c in w:
        z=(1 if c>0 else 4)
        if out and out[-1][0]==abs(c):
            z=(out.pop()[1]+z)%5
        if z:
            out.append((abs(c),z))
    return out

def points(w):
    a=b=r=0
    states=[(a,b,r)]
    for c,d in reduced(w):
        if c==1:
            a=(a+d)%5
        else:
            b=(b+d)%5
            r=(r+a*d)%5
        states.append((a,b,r))
    assert states[0]==states[-1]
    return states

a,b=[1],[2]
X=a+b+a
Y=2*inv(b)+2*a+2*inv(b)
H=X+inv(Y)*2+X*2+inv(Y)*2+X*2+inv(Y)+X+Y*2+X*2+Y*2+X*2+Y
t=a*2+b
u,v=points(H),points(inv(t)+H+t)
assert len(u)==53 and u[32]==(4,0,1) and v[35]==(4,2,3)
for p in (u[32],v[35]):
    assert (u+v).count(p)==1
    print('private point',p)
