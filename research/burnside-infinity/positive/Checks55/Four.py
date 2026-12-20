"""codex-2f29. Six independent Magnus signatures in characteristic five.
Pure Python verifier. No HWW collection or precomputed ideal is assumed."""
from collections import defaultdict
from itertools import product, combinations
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertions")

U = 'bbbaabbbababbbaabbbababbaaabbababb'
V = 'ababbaaabbababbbaabbbababbbaa'
keys = (1239,1365,1399,4757,5483,4949)
forms = {key: {} for key in keys}
for line in Path(__file__).with_name('witness.txt').read_text().splitlines():
    key, code, c = map(int,line.split())
    t = bin(code)[3:].translate(str.maketrans('01','ab'))
    assert t not in forms[key] and 1 <= c <= 4 and 5 <= len(t) <= 12
    forms[key][t] = c
assert all(forms.values())

# A context value is the coefficient of P (M(r)^5-1) Q in a form.
# M(r)^5-1 = (M(r)-1)^5 starts in degree at least 5, so all relevant
# (prefix, middle, suffix) splits have middle length at least 5.
contexts = defaultdict(list)
subwords = {''}
for key, form in forms.items():
    for term, c in form.items():
        for i in range(len(term)):
            for j in range(i+1, len(term)+1):
                subwords.add(term[i:j])
                if j-i >= 5:
                    contexts[key,term[:i],term[j:]].append((term[i:j],c))

# The middle coefficients are scattered-subword counts modulo five.
# Inverse letters are handled by four positive letters, appropriate for this
# quotient after the two generator fifth powers have been checked.
positions = {w:i for i,w in enumerate(sorted(subwords,key=lambda w:(len(w),w)))}
updates = {c: [(positions[v],positions[v[:-1]]) for v in reversed(positions)
               if v.endswith(c)] for c in 'ab'}
def magnus(w):
    p = [0]*len(positions)
    p[0] = 1
    for c in w:
        for i,j in updates[c]:
            p[i] += p[j]
    return p

def label(w):
    p = magnus(w)
    return tuple(sum(c*p[positions[t]] for t,c in f.items()) % 5
                 for f in forms.values())

def verify(r):
    p = magnus(r*5)
    nonzero = {}
    for pair, terms in contexts.items():
        value = sum(c*p[positions[t]] for t,c in terms) % 5
        if value:
            key, a, b = pair
            assert len(r) == 9
            assert len(a)+len(b) <= 2
            nonzero[pair] = value
    # Equality of all context values with the same concatenation P Q.
    for (key, a, b), x in nonzero.items():
        w = a+b
        for i in range(len(w)+1):
            assert nonzero.get((key,w[:i],w[i:]),0) == x
    return tuple(nonzero.get((k,'',''),0) for k in keys)

def plus(a,b):
    return tuple((x+y)%5 for x,y in zip(a,b))
def neg(a):
    return tuple(-x%5 for x in a)
def text(a):
    return ''.join(map(str,a))

def line(a):
    s = next(x for x in a if x)
    return tuple(x * pow(s,-1,5) % 5 for x in a)

def supports(labels, target):
    groups = defaultdict(list)
    for r, v in labels.items():
        groups[line(v)].append(r)
    assert len(groups) == 10
    names = {axis:chr(65+i) for i,axis in enumerate(sorted(groups))}
    for axis in sorted(groups):
        print(names[axis], text(axis), *groups[axis])
    for n in range(1,5):
        seen = 0
        for axes in combinations(sorted(groups),n):
            for coeffs in product(range(1,5),repeat=n):
                if all(sum(a*b for a,b in zip(column,coeffs))%5 == t
                       for column,t in zip(zip(*axes),target)):
                    print('support', ''.join(names[v] for v in axes),coeffs)
                    seen += 1
        print(n, 'directions, representations', seen)
        assert seen == (3 if n==4 else 0)

def run():
    roots = {}
    zero = (0,)*len(keys)
    for k in range(1,10):
        for letters in product('ab',repeat=k):
            r = ''.join(letters)
            value = verify(r)
            rot = min(r[i:]+r[:i] for i in range(k))
            assert roots.setdefault(rot,value) == value
        print('checked all roots of length', k, flush=True)
    labels = {w:v for w,v in roots.items() if v != zero}
    assert len(labels) == len(set(labels.values())) == 24
    print('nonzero cyclic classes')
    for w, v in labels.items():
        print(w, text(v))
    signed = set(labels.values())
    assert signed == {neg(v) for v in signed}
    target = label(U+''.join(c*4 for c in reversed(V)))
    print('target', text(target))
    supports(labels,target)
    reachable = {zero:[]}
    for i in range(5):
        print('at most',i,'factors',len(reachable))
        if target in reachable:
            assert i == 4
            print('first representation in signature space',*reachable[target])
            return
        old = reachable.copy()
        for v, seq in old.items():
            for r, w in labels.items():
                reachable.setdefault(plus(v,w),seq+[r])
    raise AssertionError('No representation through 4')

if __name__ == '__main__':
    run()
