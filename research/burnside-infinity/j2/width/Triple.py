"""A subdirect product of two UT(6,5) groups, modulo shared center."""
assert __debug__
J2='aabABABaBBabAbABababABBABaBabAABabbabAbbAB'
i=0
s=''
for c in J2:
    if c=='a': i+=1
    elif c=='A': i-=1
    else:
        assert 0<=i<=2
        s+=('xyz' if c=='b' else 'XYZ')[i]
assert i==0 and s=='zYXYYzyXyzYYXYzXyyzyyX'
print('height rewrite',s)
def mul(a,b):
    return [[sum(a[i][k]*b[k][j] for k in range(6))%5 for j in range(6)] for i in range(6)]
I=[[int(i==j) for j in range(6)] for i in range(6)]
def power(g,n):
    r=I
    for _ in range(n):r=mul(r,g)
    return r
def compute(path):
    def letter(c):
        g=[row[:] for row in I]
        for j,t in enumerate(path):g[j][j+1]=int(t==c)
        assert power(g,5)==I
        return g
    x,y=letter('x'),letter('y')
    images={'x':x,'y':y,'z':x}
    w=I
    for c in s:w=mul(w,power(images[c.lower()],1 if c.islower() else 4))
    return w
for path,v in [('xxyyy',0),('xyxyy',1)]:
    w=compute(path)
    print(path,'top right',w[0][5])
    assert w[0][5]==v
    w[0][5]=0
    assert w==I
