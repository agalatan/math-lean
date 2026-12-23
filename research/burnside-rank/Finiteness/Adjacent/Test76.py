"""Replays 76-letter test by free reduction; no fifth-power assumption needed here."""
def inv(x):return x[::-1].swapcase()
def red(x):
    y=''
    for c in x:y=y[:-1] if y and inv(c)==y[-1] else y+c
    return y
def cm(x,y):return red(inv(x)+inv(y)+x+y)
def cyc(x):
    x=red(x)
    while len(x)>1 and x[0]==inv(x[-1]):x=x[1:-1]
    return x
def val(word,x,y):
    table=dict(a=x,A=inv(x),b=y,B=inv(y))
    return red(''.join(table[t] for t in word))
def by(x,t):return red(inv(t)+x+t)
p=cm("b","a")
q=by(p,"a")
d=cm(p,"a")
U=val("aBABAbAbabaB",p,d)
w=val("aBa",p,q)
k=val("aBBAbA",p,q)
def s(word):
    return by(val(word,by("a","b"),"B"),p)
assert s(p)==inv(p) and s(q)==inv(q)
assert s(w)==inv(w)
assert red(k+s(k))==U
assert s(U)==by(U,k)
z=by(k,w)
assert z==red(inv(p)*2+w+inv(p))
assert s(z)==by(inv(z),inv(p))
assert red((p+z)*3)==red(inv(s(z))+w+z)
t=red(by(w,p*2)+inv(by(w,p*3))*2+inv(by(w,p)))
assert U==red(w+t+w)
assert cyc(cm(U,w))==cyc(cm(t,w))
assert len(cyc(cm(U,w)))==76
def sigma(word):return s(by(val(word,"A","b"),"aa"))
assert sigma(p)==q and sigma(q)==p and sigma(sigma(U))==U
assert red("a"+sigma("a"))==p
v=cyc(by(U,"a")+inv(sigma(U)))
assert len(v)==78

T=cm(cm(U,'b'),U)
assert len(T)==len(cyc(T))==182

if __name__=='__main__':
    import sys
    if sys.argv[1:]==['--search']:
        for name,t in [('short',cm(U,w)),('swap',v),('adjacent',T)]:
            print(name,cyc(t))
            print(name+'2',cyc(t)*2)
    else:
        print("w",w)
        print("U",U)
        print("length 76",cyc(cm(U,w)))
        print("length 78",v)
