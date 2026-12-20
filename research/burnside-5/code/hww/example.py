# codex-8e3d, #173. Direct integral check of the short product for [4,2].
from functools import lru_cache
from itertools import product
from table import rel, reduce_word, inverse

def magnus(w, degree=6):
    # Right multiplication by (1+X) or its inverse, through the cut.
    # Descending for positive steps, ascending for inverse steps.
    stop = 1 << degree
    f = [0]*(2*stop)
    f[1] = 1
    for c in w:
        assert c in 'abAB'
        v = int(c.lower() == 'b')
        if c.islower():
            for i in range(stop-1, 0, -1):
                f[2*i+v] += f[i]
        else:
            for i in range(1, stop):
                f[2*i+v] -= f[i]
    return f

def ab(w):
    return w.translate(str.maketrans('uU','bB'))

word = ab(rel(4,2))
roots = ['bAbaBABB', 'BBAbababbABabab', 'AbaBBAABBab']
match = ''.join(w*5 for w in roots)
delta = reduce_word(word + inverse(match))



def lyndon(w):
    return all(w < w[i:] for i in range(1,len(w)))

@lru_cache(None)
def C(w):
    if len(w)==1:
        return w
    i=next(i for i in range(1,len(w)) if lyndon(w[i:]))
    u,v=C(w[:i]),C(w[i:])
    return reduce_word(inverse(u)+inverse(v)+u+v)


def label(i):
    return bin(i)[3:].replace('0','a').replace('1','b')

def sixth():
    # The index is the binary Lyndon word with a sentinel 1.
    first='BBBBAbabA'
    for i,n in [(5,5),(9,3),(11,-8),(17,5),(19,5),(23,6),(33,-2),
                (35,-7),(37,9),(39,16),(47,-17),(65,7),(67,-4),(69,-1),
                (71,-10),(75,10),(77,28),(79,2),(87,15),(95,31)]:
        w=label(i)
        assert lyndon(w)
        first+=(C(w) if n>0 else inverse(C(w)))*abs(n)
    return [reduce_word(first),'bbABBB','babbabAB','AbaBBABB','bbbAbaBaa']

def check(products,d):
    rhs = ''.join(w*5 for w in products)
    f,h = magnus(word,d+1),magnus(rhs,d+1)
    i = next(i for i in range(len(f)) if f[i]!=h[i])
    assert len(label(i)) == d+1
    print('degree',d,'root lengths',list(map(len,products)))
    print('first difference',label(i),f[i],h[i])

lines = ['a'+'b'*t for t in range(5)]+['b']
def fifth(w):
    return [v%5 for v in magnus(w*5)[32:]]
def solve(vecs,target):
    # Solve the linear equations over F_5 by a small exhaustive search.
    equations = list(zip(target,*vecs))
    for x in product(range(5),repeat=len(vecs)):
        if all((e[0]-sum(v*w for v,w in zip(x,e[1:])))%5==0 for e in equations):
            yield x

def lower_bound():
    columns = [fifth(w) for w in lines]
    target = magnus(word)[32:]
    (scalar,) = solve([v[:32] for v in columns],target[:32])
    diff = [[(i-j)%5 for i,j in zip(fifth(w+'ABab'),v)] for w,v in zip(lines,columns)]
    rhs = [e[0]-sum(v*w for v,w in zip(scalar,e[1:])) for e in zip(target,*columns)]
    solutions = list(solve(diff,rhs))
    bounds = [sum(1 if s else 2 if k else 0 for s,k in zip(scalar,sol)) for sol in solutions]
    print(lines,scalar,solutions,bounds)
    assert sum(bool(v) for v in scalar)==3 and min(bounds)==5

if __name__ == '__main__':
    print("lengths",len(word),len(match),len(delta))
    print("roots",*roots)
    check(roots,5)
    check(sixth(),6)
    lower_bound()
