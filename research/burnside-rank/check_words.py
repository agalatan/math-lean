"""codex-2f29. Check word identities and lengths in the 23 Dec 2026 synthesis."""
def inv(s):
    return s[::-1].swapcase()
def red(s, fifth=True):
    out=[]
    for c in s:
        if out and out[-1]==c.swapcase(): out.pop()
        elif fifth and out[-2:]==[c,c]: out[-2:]=[c.swapcase()]*2
        else: out.append(c)
    return ''.join(out)
def syll(s):
    w=red(s).lower()
    return sum(i==0 or w[i-1]!=c for i,c in enumerate(w))
X,Y='aba','BBaaBB'
t,u=X+inv(Y),inv(Y)+inv(X)
def mu(t):return (t+t[::-1])*2+t
A,C=mu(t),mu(u)
H=A+inv(C)
def delta(w):return w+inv(w.swapcase())
r,q=t+t[::-1],u+u[::-1]
assert red(r)==red(X+inv(Y)*2+X) and red(q)==red(inv(Y)+inv(X)*2+inv(Y))
assert syll(r)==syll(q)==11
assert red(delta(A),False)==red(r*5,False)
assert red(delta(C),False)==red(q*5,False)
assert red(H,False)==red(X+inv(Y)*2+X*2+inv(Y)*2+X*2+inv(Y)+X+Y*2+X*2+Y*2+X*2+Y,False)
assert syll(H)==52
assert red(H+delta(C)+inv(H)+delta(H)+inv(delta(A)),False)==''
assert red(''.join(H*i+delta(H)+inv(H)*i for i in reversed(range(5)))+inv(delta(H*5)),False)==''
for name,w in [('r',r),('q',q),('H',H)]:
    print(name,syll(w),len(red(w)),red(w))
a,b='a','b'
for i in range(5):a,b=a+b,b+a
W=a+inv(b)
W54=red(''.join({'a':'aB','A':'bA'}.get(c,c) for c in W),False)
assert len(W)==64 and len(W54)==54
assert W54=='abaaBabaBaabaaBaabaBabaaBabABAAbABAbAABAAbAABAbABAAbAB'
print('W54', W54)
