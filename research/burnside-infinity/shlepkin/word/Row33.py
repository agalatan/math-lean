def normalize(seq):
    st=[]
    for f,m in seq:
        if st and st[-1][0]==f: m=(m+st.pop()[1])%5
        if m:st.append((f,m))
    while st and st[0][0]==st[-1][0]:
        f,m=st.pop();m=(m+st[0][1])%5
        if m: st[0]=(f,m)
        else: st.pop(0)
    return st
def spelling(w):
    return ''.join(('xy' if m<=2 else 'XY')[f]*min(m,5-m) for f,m in w)
def show(w):
    print(spelling(w),''.join(str(e) for f,e in w))
    return w
def rot(w,i):return w[i:]+w[:i]
def fifth(u):
    r=[]
    for f,e in reversed((u[:2]*5)[len(u):]):r.append((f,5-e))
    return r
def pair(s):
    d={'ab':'x','ba':'y','BA':'X','AB':'Y'}
    return ''.join(d[s[i:i+2]] for i in range(0,len(s),2))
def seq(s):
    return [('xy'.index(c.lower()),1 if c.islower() else 4) for c in s]
raw=dict(l.split() for l in open('words.txt'))['33']
orig=pair(raw)
print('row 33',orig)
w=show(normalize(seq(orig)))
w=show(rot(w[::-1],16))
w=show(rot(w,14))
v=show(fifth(w[:4]))
w=show(normalize(v+w[4:]))
w=show(rot(w,11))
x=show(rot(w,7))
y=show([(1-f,5-e) for f,e in rot(w,21)])
w=show(normalize(x+y))
w=show(rot(w,11))
v=show(fifth(w[:6]))
w=show(normalize(v+w[6:]))
w=show(rot(w,10))
v=show(fifth(w[:6]))
w=show(normalize(v+w[6:]))
w=show(rot(w,13))
print('target','aBAABBAABabABabbaabbaBAb'.translate(str.maketrans('abAB','xyXY')))
assert spelling(w) == 'xYXXYYXXYxyXYxyyxxyyxYXy'
