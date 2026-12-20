"""codex-2f29. A word certificate for the reverse pentagon, independent of graph folding."""
from pathlib import Path
import sys

def inverse(w):
    return w[::-1].swapcase()

def normal(w):
    out=[]
    for c in w:
        assert c in 'aAbB'
        x=c.lower()
        k=out.pop()[1] if out and out[-1][0]==x else 0
        k=(k+(1 if c.islower() else -1))%5
        if k:
            out.append((x,k))
    return ''.join(x*k if k<=2 else x.upper()*(5-k) for x,k in out)

# In order of short.txt. The first five symbols are the v_i, then the
# fifths of two helpers, then the fifths on earlier lines of short.txt.
# A negative symbol means the inverse. The empty tuple means the identity.
proof=[
    (-5,-1), (-4,-5,-1), (), (2,), (-9,3,2), (8,-5,-1), (7,2), (), (), (), (),
    (-6,-4,13,8,-5,-1), (-4,-5,-1), (-4,-5,-1), (-5,-1),
    (19,-6,-4,13,8,22,-5,-1), (), (), (7,2), (23,19,-6,-4,13,8,22,-5,-1)
]

def verify(folder):
    if not __debug__:
        raise RuntimeError('Enable assertions')
    a,b,c,d,e=marked=[normal('ABa'*i+'B'*i+'abA'+('b'*(i-1) if i else 'B')+'Aba'*(i+1))
                       for i in range(5)]
    assert normal(a+b+c+d+e)==normal('abABB'*5)
    roots=(folder/'Reverse.txt').read_text().split()
    assert len(roots)==29 and all(w==normal(w) for w in roots)
    assert normal(''.join(w*5 for w in roots))==normal(a+e+d+c+b)
    active={j+1 for j,w in enumerate(roots) if normal(w*5)}
    table=(folder/'short.txt').read_text().splitlines()
    assert len(table)==len(proof)==len(active)==20
    generators=marked+['Ababba'*5,'AAba'*5]
    for row,expr in zip(table,proof):
        i,n,m,q,h=row.split()
        i=int(i)
        active.remove(i)
        assert len(roots[i-1])==int(n) and len(q)==int(m)<=26 and normal(q)==q
        assert all(1<=abs(j)<=len(generators) for j in expr)
        g=normal(''.join(generators[j-1] if j>0 else inverse(generators[-1-j]) for j in expr))
        assert (g or '.')==h and normal(inverse(g)+q+g)==roots[i-1]
        generators.append(q*5)
    assert not active

if __name__=='__main__':
    verify(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent.parent/'data')
    print('All 20 reverse conjugators verified by literal products')
