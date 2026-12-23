# research/burnside-factors/PartnerComm.py
# codex-2127, #680. Simultaneous based powers in the S139 normal quotient.
from pathlib import Path
import runpy
from collections import deque

if not __debug__:
    raise RuntimeError("run with assertions enabled")

source = Path(__file__).parent / '../burnside-5/code/shear/adian-angles.py'
angles = runpy.run_path(str(source))
C = 'xyXY'


def inv(w):
    return w[::-1].swapcase()


def free(w):
    out = []
    for a in w:
        if out and out[-1]==a.swapcase():
            out.pop()
        else:
            out.append(a)
    return ''.join(out)


def turn_graph(words):
    paths = [0]
    edges = []

    def fresh():
        paths.append(len(paths))
        return len(paths)-1

    def find(i):
        while paths[i] != i:
            paths[i] = paths[paths[i]]
            i = paths[i]
        return i

    def join(i,j):
        i,j = find(i),find(j)
        if i==j:
            return False
        paths[max(i,j)] = min(i,j)
        return True

    for w in words:
        cur = 0
        for char in w:
            row = [cur]+[fresh() for _ in range(4)]
            edges.append(('xy'.index(char.lower()),row))
            cur = row[1 if char.islower() else 4]
        join(cur,0)
    changed = True
    while changed:
        steps={}
        changed = False
        for color,row in edges:
            for a,b in zip(row,row[1:]+row[:1]):
                old = steps.setdefault((find(a),color),find(b))
                changed |= join(b,old)
    both = {i for i,c in steps if (i,1-c) in steps}
    assert 0 in both
    for i,c in steps:
        assert i in both or steps[i,c]!=i
    result = {}
    vertices = 0
    for i,c in steps:
        if i not in both:
            continue
        row=[i]
        for j in range(5):
            row.append(steps[row[-1],c])
        assert len(set(row)) == 5 and row[-1]==i
        result[i,c] = {j:v for j,v in enumerate(row[1:5],1) if v in both}
        vertices += min([i]+list(result[i,c].values())) == i
    return result,len(both),vertices

def read(ts,i,word):
    for c,v in word:
        i = ts[i,c].get(v)
        if i is None:
            return
    return i


short = angles['P']
shift = angles['shift']
earn = angles['earn']
rev = angles['rev']


def labels(phase):
    sign = 1 if phase%4 < 2 else -1
    return [sign*i % 5 for i in ([1,2] if phase in (0,19) else [1])]


def payments():
    # The long face and its short neighbour are read in the same direction.
    # Record the long turns at both ends of a directed edge.
    states = [(i,a,b,p) for i in range(20) for a in labels(i)
              for b in labels((i+1)%20) if (a,b)!=(3,2) for p in short]
    assert len(states)==1344

    def opposite(v):
        i,a,b,p = v
        return (18-i)%20, 5-b, 5-a, rev(shift(p))

    def cost(v):
        return 96//len(v[3])+1  # eighths

    def transitions(v):
        i,_,b,p = v
        j = (i+1)%20
        for c in labels((j+1)%20):
            if (b,c)==(3,2):
                continue
            for q in short:
                yield (j,b,c,q), earn[shift(p),q,b]

    # Find candidate payments. The subsequent local checks suffice.
    F = {v:cost(v) for v in states}
    todo = deque(states)
    while todo:
        v = todo.popleft()
        for w,e in transitions(v):
            value = F[v]+cost(w)-8*e
            if value>F[w]:
                assert value<=200
                F[w] = value
                todo.append(w)

    h = {v:cost(v)+F[opposite(v)]-F[v] for v in states}  # sixteenths
    H = {}
    count = 0
    for v in states:
        i,a,_,p = v
        u = opposite(v)
        assert opposite(u)==v and h[v]+h[u]==2*cost(v)
        for w,e in transitions(v):
            assert h[u]+h[w]<=16*e
            count += 1
        H[i,a,p] = max(0,H.get((i,a,p),0),h[v])
    print("run states, transitions, max payment /16",len(h),count,max(H.values()))
    assert count==81536 and max(H.values())==200
    return H


def certificate(turns):
    H = payments()

    # The third entry distinguishes long phases from length-2 and length-4 types.
    long = [(i,d,0) for i in range(20) for d in labels(i)]
    phases = short + long

    def debit(p):
        return 12//len(p) if len(p)!=3 else 0

    def credit(p,q,d):
        a,b = len(p)!=3,len(q)!=3
        if a and b:
            return min(32,earn[shift(p),q,d])
        if a:
            if (p[1]+q[1])%5 != d:
                return 28
            price = H[19-q[0],5-q[1],shift(p)]
            return min(28,(472-price)//16)
        phase = (p[0]+1)%20
        if b:
            a = (d-q[0])%5
            if a not in labels(phase):
                return 28
            return min(28,(472-H[phase,a,rev(q)])//16)
        return 0 if q[0]==phase and q[1]==d else 28

    F = {(p,d):sorted((credit(p,q,d),q) for q in phases)
         for p in phases for d in range(1,5)}
    T = {(i,t,p):-debit(p) for i,t in turns for p in phases}
    todo = deque(T)
    queued = set(todo)
    while todo:
        u = todo.popleft()
        queued.remove(u)
        i,t,p = u
        x = T[u]
        for d,j in turns[i,1-t].items():
            for e,q in F[p,d]:
                if x+e >= 0:
                    break
                v = j,1-t,q
                z = x+e-debit(q)
                if z < T[v]:
                    assert z >= -57, z
                    T[v] = z
                    if v not in queued:
                        todo.append(v)
                        queued.add(v)
    inequalities = 0
    for (i,t,p),x in T.items():
        assert x <= -debit(p)
        for d,j in turns[i,1-t].items():
            for e,q in F[p,d]:
                assert T[j,1-t,q] <= x+e-debit(q)
                inequalities += 1
    return min(T.values()),len(T),inequalities


def verify_padding(ts, expected):
    c = [(0,1),(1,1),(0,4),(1,4)]
    starts = [i for i,t in ts if t == 0]
    loops = [i for i in starts if read(ts,i,5*c) is not None]
    assert len(loops)==expected and all(read(ts,i,5*c)==i for i in loops)
    packet = 'xYxYx'
    neutral = packet + ''.join(a*4 for a in reversed(packet))
    # Replay the neutral spelling with literal generator corrections.
    letters = packet
    corrections = ''
    for a in reversed(packet):
        assert letters.endswith(a)
        letters = letters[:-1]
        corrections += letters + a*5 + inv(letters)
    assert free(neutral) == free(corrections)
    # First and last c-blocks are context. At each separator combine
    # either its following x or its preceding inverse y.
    word = c*10
    for char in packet:
        if char == 'Y':
            assert word[-1]==(1,4)
            word[-1]=(1,3)
            word.extend(c*10)
        else:
            word.extend([(0,2)]+c[1:]+c*9)
    assert len(word)==240
    assert all(read(ts,i,word) is None for i in starts)


def normal(w):
    # Normal form in D as alternating syllables.
    out = []
    for a in w:
        t = a.lower()
        d = 1 if a==t else -1
        if out and out[-1][0]==t:
            d += out.pop()[1]
        if d%5:
            out.append((t,d%5))
    return out


def limits():
    def based(g):
        return g+C*5+inv(g)
    assert free('XYYX'+C)=='XYXY'
    assert normal(based('XYYX'))[:4]==normal('XYXY')
    assert normal(based('yxy'))[:5]==normal('yxyxy')
    assert free(inv('XYXY')+'yxyxy'+'x')=='yx'*5

    g,r = 'XYXXY','yxyxy'
    assert free(g+inv(C)+'xy'*5)==r
    assert normal(based(g))!=normal(based(r))


def fiber_words(p,q,t):
    # For q*y^-1 use t^5 (y*t*y^-1)^5. Lift the difference
    # between corresponding prefixes as a product of fifth powers.
    assert len(p)==len(q)==81
    assert len(angles['codes'])==4
    for v in angles['codes']:
        assert len(v)==42
        assert all(v.count(a)==v.count(a.upper()) for a in 'xy')
        for a in (p,q):
            left = right = ''
            roots = []
            for ch in v:
                if ch=='y':
                    diff = [t,'y'+t+'Y']
                elif ch=='Y':
                    diff = ['Y'+inv(r)+'y' for r in reversed([t,'y'+t+'Y'])]
                else:
                    diff = []
                roots = [right+r+inv(right) for r in diff]+roots
                left += {'x':a,'X':inv(a),'y':'y','Y':'Y'}[ch]
                right += {'x':a,'X':inv(a),'y':q,'Y':inv(q)}[ch]
            assert free(right+inv(left))==free(''.join(r*5 for r in roots))


def verify():
    assert free('YX'+C)=='XY'
    assert free('XY'+5*C+'yx')==free('YX'+5*C+'xy')
    gs = [''] + ['x'*i+'y'*j for i in range(1,5) for j in range(5) if (i,j)!=(4,4)]
    z = 'xxyyXXYY'
    t = z.swapcase()
    p,q = z*5+'x'+z*5,t*5+'y'+t*5
    for w,r,a in [(p,z,'x'),(q,t,'y')]:
        assert free(w+inv(a))==free(5*r+5*(a+r+inv(a)))
    generators = [g+C*5+inv(g) for g in gs]+[p,q]
    loops = ['y'*i + w + 'Y'*i for w in generators for i in range(5)]
    ts,e,v = turn_graph(loops)
    assert e-v+1==len(loops)==110
    verify_padding(ts,500)
    result = (e,v,*certificate(ts))
    print("edges, vertices, minimum, states, transitions",result)
    assert result==(2065,1956,-54,322140,30054960)
    limits()
    fiber_words(p,q,t)


if __name__ == '__main__':
    verify()
