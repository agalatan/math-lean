"""Spell the two words using capitals for inverses of x and y."""
assert __debug__
def inv(w):
    return w[::-1].swapcase()
def comm(u,v):
    return inv(u)+inv(v)+u+v
def num(w,i):
    return w*i if i>=0 else inv(w)*(-i)
def red(w):
    s=[]
    for c in w:
        i=c.lower()
        d=((s.pop()[1] if s and s[-1][0]==i else 0)+(1 if c==i else -1))%5
        if d:s.append((i,d))
    return ''.join(num(i,d if d<=2 else d-5) for i,d in s)
def mark(i):
    c='Xyx'
    return num(c,-i)+'Y'*i+'xyX'+num('y',i-1)+c*(i+1)
z,p,q,r,s=map(mark,range(5))
a,b,m=z+p,r,p+z
u=comm(comm(a,m),m)
v=a
for _ in range(4):v=comm(v,b)
for name,w in [('z',z),('p',p),('a',a),('m',m),('b',b),('U',u),('other',v)]:
    w=red(w)
    assert w==red(w)
    print(name,len(w),w)
