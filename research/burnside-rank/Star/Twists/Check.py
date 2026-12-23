"""Direct free-product replay and finite-radius constraints. Requires Python 3."""
import itertools
from collections import Counter
import sys

def reduce_word(*words):
    out = []
    for w in words:
        for i, t in w:
            if out and out[-1][0] == i:
                t = (t + out.pop()[1]) % 5
            if t:
                out.append((i,t))
    return tuple(out)

def parse(w):
    assert set(w) <= set('xyXY')
    return reduce_word([(int(c.lower()=='y'), 1 if c.islower() else 4) for c in w])

def decode(s):
    assert set(s) <= set('1234') and len(s)%2 == 0
    return tuple((i%2, int(c)) for i,c in enumerate(s))

def signed(w):
    """Cyclic reduction, then canonical rotation up to inversion with its sign."""
    while len(w)>1 and w[0][0] == w[-1][0]:
        w = reduce_word(w[1:], w[:1])
    assert len(w)>=2
    forms = {}
    for d, v in [(1,w), (-1,tuple((i,5-t) for i,t in reversed(w)))]:
        for j in range(len(v)):
            if v[j][0]==0:
                u = ''.join(str(t) for i,t in v[j:]+v[:j])
                assert forms.setdefault(u,d)==d
    u = min(forms)
    return u,forms[u]

def rank(rows):
    pivots = {}
    for row in rows:
        a = {w:t%5 for w,t in row.items() if t%5}
        while a:
            w = max(a)
            if w not in pivots:
                pivots[w] = {k:t*pow(a[w],-1,5)%5 for k,t in a.items()}
                break
            c = a[w]
            for k,t in pivots[w].items():
                a[k] = (a.get(k,0)-c*t)%5
                if not a[k]:
                    del a[k]
    return len(pivots)

def orbit(terms, classes):
    rows = []
    for a,b,f in itertools.product(range(1,5),range(1,5),range(2)):
        row = Counter()
        for w,t in terms:
            image = tuple((i^f, (b if i else a)*z%5) for i,z in w)
            label,d = signed(image)
            assert label in classes
            row[label] += t*d
        rows.append(row)
    return rows

def main():
    with open(sys.argv[1]) as file:
        laws = [parse(line.split()[-1]) for line in file if line.startswith('basis ')
                and int(line.split()[1])>564]
    listed = {signed(w)[0] for w in laws}
    assert len(listed)==len(laws)==31
    short = {signed(decode(''.join(v)))[0] for n in (2,4)
             for v in itertools.product('1234',repeat=n)
             if n==2 or v[:2]!=v[2:]}
    assert len(short)==68 and len(short & listed)==29
    # Extra names are unused by these particular orbit relations.
    old = orbit([(decode('1112'),1),(decode('1121'),1)], short)
    assert rank(old)==8
    seen = set()
    times = Counter()
    types = Counter()
    new = []
    with open(sys.argv[2]) as file:
        for line in file:
            label,count,cut,*roots = line.split()
            assert label not in seen and len(label)==4
            seen.add(label)
            target = decode(label)
            ty = signed(target)[0]
            assert ty not in listed
            seq = list(map(parse,roots))
            assert len(seq)==int(count)
            assert all(signed(r)[0] in listed for r in seq)
            assert reduce_word(*(r*5 for r in seq)) == reduce_word(target*5)
            n = max(4,sorted(map(len,seq))[-2])
            assert n == int(cut)
            times[n] += 1
            types[(ty,len(seq))] += 1
            relation = [(target,1)] + [(r,-1) for r in seq]
            images = orbit(relation, short)
            if label == '2444':
                assert n==19 and rank(old+images)==16
                new = images
    assert len(seen)==20
    assert {t for t,c in types}=={'2131','1213','1131','2223','2324'}
    assert all(v==4 for v in types.values())
    print('classes and placement counts',sorted(types))
    print('based upper thresholds',sorted(times.items()))
    unit = [{w:1} for w in sorted(listed)]
    assert rank(unit+old)==39 and rank(unit+old+new)==47
    print('ranks before zeros',rank(old),rank(old+new))
    print('ranks with zeros',rank(unit+old),rank(unit+old+new))
    print('profile dimension at most',116-rank(unit+old+new),'from 19')
    print('short central dimension at most',68-rank(unit+old+new)+2)

if __name__ == '__main__':
    main()
