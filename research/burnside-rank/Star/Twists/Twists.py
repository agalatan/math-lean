"""Reproduce the two-generator free group identities behind the products."""
from collections import deque
from Check import parse, reduce_word, signed
import sys

def inverse(w):
    return w[::-1].swapcase()

def reduce_free(w):
    out = []
    for c in w:
        if out and out[-1]==c.swapcase():
            out.pop()
        else:
            out.append(c)
    return ''.join(out)

def exponents(w):
    return tuple(w.count(c)-w.count(c.upper()) for c in 'xy')

def apply(P,w):
    a,b = P
    sub = {'x':a,'X':inverse(a),'y':b,'Y':inverse(b)}
    return reduce_free(''.join(sub[c] for c in w))

def compose(A,B):
    return tuple(apply(A,u) for u in B)

def power(w,k):
    return reduce_free((w if k>=0 else inverse(w))*abs(k))

identity = ('x','y')
C = 'xyXY'
U = ('x','yxxxxx')
V = ('xYYYYY','y')
slopes = [(2,1),(5,2),(1,0),(2,-1),(3,-2),(1,-1),
          (1,-2),(0,1),(2,5),(1,2),(1,1),(3,2)]

def lifts():
    # Elementary changes fixing C. Verify each inverse in the free group.
    steps = [(('x','yx'),('x','yX')),(('xY','y'),('xy','y'))]
    steps = [v for a,b in steps for v in [(a,b),(b,a)]]
    chosen = {}
    todo = deque([(identity,identity)])
    seen = set()
    while len(chosen)<len(slopes):
        P,Q = todo.popleft()
        key = tuple(exponents(w) for w in P)
        if key in seen:
            continue
        seen.add(key)
        if key[0] in slopes:
            assert compose(P,Q)==compose(Q,P)==identity and apply(P,C)==C
            chosen.setdefault(key[0],(P,Q))
        for a,b in steps:
            todo.append((compose(P,a),compose(b,Q)))
    return [chosen[v] for v in slopes]

L = lifts()

def twist(i,sign):
    P,Q = L[i]
    return compose(P,compose(('x','y'+power('x',5*sign)),Q))

def verify(i,j,t,a,listed):
    P,Q = L[i]
    base = compose(P,('x','y'+power('x',t)))
    undo = compose(('x','y'+power('x',-t)),Q)
    B = identity
    for k in range(1,(j-i)%12):
        B = compose(B,twist((i+k)%12,1))
    # Verify B A_j B^{-1} = base V base^{-1} without expanding B^{-1}.
    assert compose(B,twist(j,1)) == compose(base,compose(V,compose(undo,B)))
    assert compose(base,compose(U,undo)) == twist(i,1)
    target,w = base
    first = w
    seq = [reduce_free(inverse(w)+inverse(C)+w)]
    for k in range(1,12):
        h = (i+k)%12
        if h==j:
            continue
        R,S = L[h]
        z = apply(S,w)
        terms = []
        for n,c in enumerate(z):
            if c in 'yY':
                suffix = apply(R,z[n+int(c=='y'):])
                r = inverse(R[0]) if c=='y' else R[0]
                terms.append(reduce_free(inverse(suffix)+r+suffix))
        new = apply(twist(h,-1),w)
        assert reduce_free(w+''.join(r*5 for r in terms)) == new
        seq.extend(terms)
        w = new
    seq.append(C)
    assert reduce_free(inverse(C)*5+w+C*5) == reduce_free(first+target*5)
    assert reduce_free(''.join(r*5 for r in seq)) == reduce_free(target*5)
    # Pass to D and substitute x -> x^a.
    def image(z):
        return parse(z.replace('x','x'*a).replace('X','X'*a))
    final = []
    for z in seq:
        v = image(z)
        if not reduce_word(v*5):
            continue
        if final and not reduce_word(final[-1],v):
            final.pop()
        else:
            final.append(v)
    assert all(signed(v)[0] in listed for v in final)
    assert reduce_word(*(v*5 for v in final)) == reduce_word(image(target)*5)
    print('omit',i,j,'shift',t,'power',a,'class',signed(image(target))[0],
          'placements',len(final))

if __name__ == '__main__':
    A = identity
    for i in range(12):
        A = compose(A,twist(i,1))
    assert A == tuple(reduce_free(inverse(C)*5+v+C*5) for v in identity)
    print('product of twelve twists checked on both generators')
    with open(sys.argv[1]) as file:
        listed = {signed(parse(line.split()[-1]))[0] for line in file
                  if line.startswith('basis ') and int(line.split()[1])>564}
    assert len(listed)==31
    for entry in [(1,8,-3,1),(8,1,-3,1),(4,8,-2,2),(8,4,-4,2)]:
        verify(*entry,listed)
