"""codex-2f29. Check all 222 circular representatives, the zero reductions,
and absence of the target defect between any two signatures through 55.
Use PYTHONPATH pointing to the Frontiera5/Checks folder."""
from collections import Counter, defaultdict
from pathlib import Path
from Four import forms, magnus, positions, plus, text, label, U, V
from compress import greedy, simplify

if not __debug__:
    raise RuntimeError('Assertions required')
here = Path(__file__).parent

# Include every nonempty middle, not only those of degree at least five.
contexts = defaultdict(list)
for key, form in forms.items():
    for term, c in form.items():
        for i in range(len(term)):
            for j in range(i+1, len(term)+1):
                contexts[key,term[:i],term[j:]].append((positions[term[i:j]],c))

def low(w):
    # All nonconstant coefficients of degree ≤2, in order a,b,aa,ab,ba,bb.
    a=b=aa=ab=ba=bb=0
    for c in w:
        if c=='a':
            aa+=a; ba+=b; a+=1
        else:
            assert c=='b'
            ab+=a; bb+=b; b+=1
    return tuple(x%5 for x in (a,b,aa,ab,ba,bb))

def verify_word(w):
    assert len(w)<=55 and low(w)==(0,)*6
    p = magnus(w)
    nonzero = {}
    for pair, terms in contexts.items():
        value = sum(c*p[i] for i,c in terms) % 5
        if value:
            key, a, b = pair
            assert len(a)+len(b) <= 2
            nonzero[pair] = value
    for (key, a, b), x in nonzero.items():
        t = a+b
        for i in range(len(t)+1):
            assert nonzero.get((key,t[:i],t[i:]),0) == x
    return tuple(nonzero.get((k,'',''),0) for k in forms)

def run():
    # The previously checked B shortenings are those of the companion package.
    original = set(Path(__import__('compress').__file__).with_name('cut.txt').read_text().splitlines())
    omit = set((here/'omitted.txt').read_text().splitlines())
    assert len(omit) == 216
    reductions = [line for line in original if line.split()[0] not in omit]
    assert len(reductions)==5548 and set(reductions)<=original
    for row in reductions:
        s,t=row.split()
        assert low(s)==low('' if t=='epsilon' else t)
    target=label(U+''.join(c*4 for c in reversed(V)))
    assert text(target)=='231132'
    signatures={(0,)*6}
    counts=Counter()
    for line in (here/'Through55.rows').read_text().splitlines():
        n,w,v=line.split()
        assert len(w)==int(n)
        assert not greedy(simplify(w))
        z=verify_word(w)
        assert text(z)==v
        counts[int(n)]+=1
        signatures.add(z)
    assert counts==Counter({45:26,50:64,55:132})
    assert len(signatures)==127
    assert all(plus(x,target) not in signatures for x in signatures)
    print('circular representatives reduced by fifth powers',dict(counts))
    print('signatures',len(signatures),'target',text(target),'compatible pairs',0)

if __name__=='__main__':
    run()
