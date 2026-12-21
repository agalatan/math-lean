# codex-8e3d, #366. Partial transports adapted from codex-2127's LocalOrbit.mjs.
# Build the two exact action matrices from scratch and verify the lower bound.
from itertools import product

if not __debug__:
    raise RuntimeError("Enable assertions")

letters = 'aAbB'


def inv(w):
    return w[::-1].swapcase()


def append(w, c):
    return w[:-1] if w.endswith(inv(c)) else w+c


# A vector is a dictionary from words to coefficients. The pivot at the
# largest column in each stored relation has coefficient one.
index = {'': 0}
relations = {}


def combine(terms, save=False):
    v = {}
    for term in terms:
        for w, a in term.items():
            v[w] = (v.get(w, 0) + a) % 5
    out = {}
    while v:
        w = max(v, key=index.get)
        a = v.pop(w)
        if a == 0:
            continue
        if w in relations:
            for u, b in relations[w].items():
                if u != w:
                    assert index[u] < index[w]
                    v[u] = (v.get(u, 0) - a*b) % 5
        else:
            out[w] = a
    if save and out:
        w = next(iter(out))
        relations[w] = {u: a*pow(out[w], -1, 5) % 5 for u, a in out.items()}
    return out


def move(v, s):
    for c in s:
        terms = []
        for w, a in v.items():
            u = append(w, c)
            if u not in index:
                return None
            terms.append({u: a})
        v = combine(terms)
    return v


def basis():
    return [w for w in index if w not in relations]


roots = ['a', 'b']
for i, j in product(('a', 'aa', 'A', 'AA'), ('b', 'bb', 'B', 'BB')):
    roots.extend([i+j, j+i])

for depth in range(1, 6):
    for w in basis():
        for c in letters:
            index.setdefault(append(w, c), len(index))
    if depth <= 2:
        w = '' if depth == 1 else 'a'
        for c in 'bB':
            assert w+c in index
            combine([{w+c: 1, w: 4}], True)
    while True:
        old = len(relations)
        for v in list(relations.values()):
            for c in letters:
                q = move(v, c)
                if q:
                    combine([q], True)
        for w in basis():
            for s in roots:
                vs = [move({w: 1}, t) for t in (s, inv(s), s+s, inv(s+s))]
                if None not in vs:
                    combine([{w: 1}, *vs], True)
        if len(relations) == old:
            break
    print('depth, columns, remaining', depth, len(index), len(basis()))

words = basis()
print('basis', words)
assert len(words) == 12
assert 'aa' in words and 'aab' in words
assert all(append(w, c) in index for w in words for c in letters)


# Lower bound. Recheck the matrices independently, making no assumption
# that all relations have already been imposed by the partial transports.
def operator(c):
    rows = [move({w: 1}, c) for w in words]
    return [tuple(v.get(u, 0) for u in words) for v in rows]


def mul(X, Y):
    cols = list(zip(*Y, strict=True))
    return [tuple(sum(a*b for a, b in zip(row, col, strict=True)) % 5
                  for col in cols) for row in X]


def sub(X, Y):
    return [tuple((a-b) % 5 for a, b in zip(x, y, strict=True))
            for x, y in zip(X, Y, strict=True)]


T, U = operator('a'), operator('b')
I = [tuple(int(i == j) for j in range(12)) for i in range(12)]
Z = sub(I, I)
assert U[0] == I[0] and mul(T, U)[0] == T[0]
for c in 'ab':
    assert mul(operator(c), operator(inv(c))) == I
for i, w in enumerate(words):
    v = [I[0]]
    for c in w:
        v = mul(v, operator(c))
    assert v == [I[i]]

A, B = sub(T, I), sub(U, I)
count = 0


def inspect(P, D, length):
    global count
    if length == 9:
        assert D == Z
        return
    q = sub(P, I)
    r = mul(q, q)
    assert mul(r, r) == Z
    count += 1
    for s, d in ((T, A), (U, B)):
        inspect(mul(P, s), mul(D, d), length+1)


inspect(I, I, 0)
assert count == 511
print('Mixed basis and neighbors checked,', count, 'norms and 512 products.')
