# research/burnside-factors/PartnerOverlapNorm.py
# codex-2127 #671: exact affine norm decomposition of cyclic-10 bad folds.
import re,itertools,sys,collections
assert len(sys.argv)==3
def mul(*ws):
    z=[]
    for w in ws:
        for c,e in w:
            if z and z[-1][0]==c:
                e=(e+z.pop()[1])%5
            if e:z.append((c,e))
    return tuple(z)
def inv(w):return tuple((c,5-e) for c,e in w[::-1])
def powr(w,n):return mul(*([w]*n if n>=0 else [inv(w)]*(-n)))
def words(n):
    for k in range(n+1):
        for c in range(2 if k else 1):
            for es in itertools.product(range(1,5),repeat=k):
                yield tuple(((c+i)%2,e) for i,e in enumerate(es))
def name(w):return ''.join('xy'[c]+str(e) for c,e in w)
def parse(s):return tuple(('xy'.index(c),int(e)) for c,e in re.findall(r'([xy])([1-4])',s))
def cyc(w):
    w=list(w)
    while len(w)>1 and w[0][0]==w[-1][0]:
        c,e=w.pop();f=(w[0][1]+e)%5
        if f:w[0]=(c,f)
        else:w.pop(0)
    return len(w)
def conjug(u,w):return mul(u,w,inv(u))
def spelling(w):
    return ''.join('xy'[c] * e for c, e in w)


def inverse(word):
    return word[::-1].swapcase()


def free(word):
    stack = []
    for c in word:
        if stack and stack[-1] == c.swapcase():
            stack.pop()
        else:
            stack.append(c)
    return ''.join(stack)


def check_free(identity):
    # Every deletion records a fifth power conjugated by the current prefix.
    tail = ''
    corrections = []
    for c in identity:
        if tail.endswith(c.swapcase()):
            tail = tail[:-1]
        else:
            tail += c
        if tail.endswith(c * 5):
            tail = tail[:-5]
            corrections.append(tail + c * 5 + inverse(tail))
    assert not tail
    assert free(identity) == free(''.join(corrections))


norms={}
for h in words(2):
  for t in words(2):
    if len(t)!=2 or len(h)!=2:continue
    ht=mul(h,powr(t,5))
    for u in words(2):
        w=conjug(u,ht)
        H=conjug(u,h)
        aux=[conjug(u,conjug(powr(h,i),t)) for i in range(-2,3)]
        maxlen=max([len(H)]+list(map(len,aux)))
        if any(cyc(v)>2 for v in [H]+aux):continue
        # exact algebra: root H^5 times five conjugates, shift i by 5 when needed
        old=norms.get(w)
        if old is None or old[0]>maxlen:norms[w]=(maxlen,u,h,t,H,aux)
bad=[]
counts=collections.Counter(); deficits=collections.Counter(); hist=collections.Counter()
for l in open(sys.argv[1]):
    if l.startswith('loss '):
        row=dict(field.split('=') for field in l.split()[1:])
        c=int(row['cyclic']); d=int(row['defect'])
        counts[c]+=1;deficits[c]+=d;hist[d]+=1
        assert row['overlap']=='1' and row['torsionDelta']=='0'
        if c==10:bad.append(parse(row['root']))
assert counts=={2:164,10:19} and deficits=={2:398,10:24}
assert hist=={1:120,2:15,3:12,5:8,6:8,7:12,8:8}
print('counts',dict(counts),'deficits',dict(deficits),'histogram',dict(hist))
for w in bad:
    if w in norms:
        m,u,h,t,H,aux=norms[w]
        print('GOOD',name(w),'u',name(u),'h',name(h),'t',name(t),'max',m)
    else:raise AssertionError(name(w))
print('good',sum(w in norms for w in bad),'of',len(bad))
assert collections.Counter(norms[w][0] for w in bad)=={11:11,13:8}
with open(sys.argv[2],'w') as f:
    for j,w in enumerate(bad):
        print(f'w{j}',name(powr(w,5)),file=f)
        m,u,h,t,H,aux=norms[w]
        A=powr(H,5)
        assert cyc(H)==2 and all(cyc(v)==2 for v in aux)
        # Exact norm product with all exponents shifted to -2..2.
        terms=[]
        literal = []
        for i in range(1,6):
            j0=(i+2)%5-2
            q=(i-j0)//5
            terms.append(conjug(powr(A,q),powr(aux[j0+2],5)))
            prefix = spelling(H) * (5*q)
            literal.append(prefix + spelling(aux[j0+2]) * 5 + inverse(prefix))
        assert mul(*terms,A)==powr(w,5)
        check_free(''.join(literal) + spelling(H)*5 + inverse(spelling(w)*5))
        for i,v in enumerate([H]+aux):
            print(f'v{j}_{i}',name(powr(v,5)),file=f)
