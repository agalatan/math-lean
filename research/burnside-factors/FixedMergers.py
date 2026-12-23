# research/burnside-factors/FixedMergers.py
"""codex-2127 · #719. Read the output of FixedFolds.cpp on stdin."""
from collections import Counter
import heapq
import sys


# A positive digit means an exponent on a, a negative digit on b.
def word(digits, start=0):
    return tuple(int(d)*(-1)**(start+i) for i, d in enumerate(digits))


def parse(token):
    c, digits = token.split(':')
    return word(digits, int(c))


def scale(w, i, j):
    return tuple((d*i) % 5 if d > 0 else -((-d*j) % 5) for d in w)


def s(w):
    return scale(w, -1, -1)


def inv(w):
    return s(w[::-1])


def mu(w):
    return (w+w[::-1])*2+w


def red(w):
    out = []
    for d in w:
        if out and d*out[-1] > 0:
            e = abs(d+out.pop()) % 5
            if e:
                out.append(e if d > 0 else -e)
        else:
            out.append(d)
    return tuple(out)


# Check a based identity in D and then exhibit it in F(a,b) with
# correction factors conjugate to the two generator fifth powers.
def lift(w):
    out = ()
    for d in w:
        g, e = (1 if d > 0 else 2), abs(d)
        out += (g,)*e if e <= 2 else (-g,)*(5-e)
    return out


def reverse_free(w):
    return tuple(-d for d in reversed(w))


def check(goal, roots):
    rhs = tuple(x for r in roots for x in r*5)
    assert red(rhs) == red(goal)
    product = sum((lift(r)*5 for r in roots), ())
    stack, corrections = [], []
    for g in lift(goal)+reverse_free(product):
        if stack and stack[-1] == -g:
            stack.pop()
        elif stack[-2:] == [g, g]:
            del stack[-2:]
            p = tuple(stack)
            corrections.append(p+(g,)+reverse_free(p))
            stack.extend([-g, -g])
        else:
            stack.append(g)
    assert not stack
    for block in [r*5 for r in corrections]+[product, reverse_free(lift(goal))]:
        for g in block:
            if stack and stack[-1] == -g:
                stack.pop()
            else:
                stack.append(g)
    assert not stack


def extras():
    # fixed path, earlier half, roots witnessing a merger
    rows = [
        ('114121243434', '112', '114121241434144'),
        ('1111214434341', '113', '111121444434444'),
        ('1131211434342', '114', '113121142434244'),
        ('112334323431', '1122', '11233432322122344', '112331344'),
        ('112234313433', '1124', '11223431332123344', '112232344'),
    ]
    for path, half, *roots in rows:
        check(word(path)+inv(mu(word(half))), list(map(word, roots)))
    assert max(len(r) for row in rows for r in row[2:]) == 17


def cyclic(w, z):
    # The unprocessed word is z w z^-1 after each rotation.
    w = red(w)
    while len(w) > 1 and w[0]*w[-1] > 0:
        z = red(z+w[:1])
        w = red(w[1:]+w[:1])
    return w, z


def proof(t, u):
    queue, seen = [], set()
    for a in (t, s(t)):
        for b in (u, s(u)):
            w, z = cyclic(mu(a)+inv(mu(b)), ())
            first = (red(t+t[::-1]),) if a != t else ()
            last = (inv(red(u+u[::-1])),) if b != u else ()
            heapq.heappush(queue, (len(w), 0, w, z, first, last))
    while queue:
        n, cost, w, z, roots, last = heapq.heappop(queue)
        if not w:
            return roots+last
        key = min(w[j:]+w[:j] for j in range(n))
        if key in seen:
            continue
        seen.add(key)
        for j in range(n):
            a = w[j:]+w[:j]
            for k in range(2, min(10, (2*n+4)//5)+1, 2):
                r = a[:k]
                if a[:5*k//2-2] != (r*5)[:5*k//2-2]:
                    continue
                for b in (red(z+w[:j]), red(z+inv(w[j:]))):
                    y, p = cyclic(inv(r)*5+a, b)
                    if len(y) <= n:
                        q = red(b+r+inv(b))
                        # Moving q^5 to the end changes the conjugator by q^5.
                        shift = red(q*5+p)
                        p = min((p, shift, red(p+y), red(p+inv(y))), key=len)
                        if p == shift:
                            pre, post = roots, (q,)+last
                        else:
                            pre, post = roots+(q,), last
                        heapq.heappush(queue, (len(y), max(cost, len(q)), y, p, pre, post))
    raise AssertionError((t, u))


def exceptional():
    # The two choices of sign on each half give the same coset.
    t, u = word('111232'), word('232444', 1)
    pairs = set()
    for i in range(1, 5):
        for j in range(1, 5):
            for flip in (1, -1):
                a, b = [tuple(flip*d for d in scale(w, i, j)) for w in (t, u)]
                pairs.add(key(a, b))
    assert len(pairs) == 16
    return pairs


def key(t, u):
    return tuple(sorted(min(w, s(w)) for w in (t, u)))


def companion():
    c, d = word('13'), word('31', 1)
    x, y = red(c+d), red(d+c)
    assert x == word('111') and y == word('323', 1)
    w = word('132324122221')
    r, h = word('3233', 1), word('44333')
    check((1,)+r+h+inv(r)+inv(h)+(4,)+inv(w), ())
    for k in (1, 2):
        a, b = red(x*k), red(y*k)
        t, u = red(a+inv(b)), red(inv(b)+inv(a))
        if k == 1:
            assert (t, u) == (word('111232'), word('232444', 1))
        assert len(t) == len(u) == 4*k+2
        # Expand the signed spelling of W, using negative exponents
        # for residues 3 and 4 even before imposing the exponent law.
        image = ()
        for e in w:
            v = a if e > 0 else b
            image += v*abs(e) if abs(e) <= 2 else inv(v)*(5-abs(e))
        check(mu(t)+inv(mu(u))+inv(image), ())
        for z in (t, u):
            root = red(z+z[::-1])
            assert len(root) == 8*k+3
            check(mu(z)+inv(s(mu(z))), (root,))

    def times(v, i):
        return ''.join(str(int(e)*i % 5) for e in v)
    v = times('132324122221', 2)
    versions = [v, times(v[::-1], 4)]
    first = min(p[i:]+p[:i] for p in versions for i in range(len(p)))
    assert first+times(first, 2) == '111132141433222214232311'


def quartets():
    # Coordinates on the independent pair X,Y, only imposing X^5=Y^5=1.
    halves = [word('14'), word('44', 1), word('23', 1), word('33')]
    def orbit(w):
        return {''.join(str(abs(x)) for x in v[j:]+v[:j])
                for v in (w, inv(w)) for j in range(len(v))}

    def edge(i, j):
        w = mu(halves[i])+inv(mu(halves[j]))
        core, z = cyclic(w, ())
        check(w+z+inv(core)+inv(z), ())
        return core

    # Both starts are available. The first test uses the same
    # change of scale on both words. The second keeps the marking.
    assert '111132141433' in orbit(scale(edge(1, 0), 2, 2))
    assert '222214232311' in orbit(scale(edge(3, 2), 2, 2))
    assert '111131222213' in orbit(edge(3, 1))
    assert '242141431323' in orbit(edge(2, 0))
    for i, j in [(3, 0), (2, 1)]:
        w = edge(i, j)
        assert any('1111223234' in orbit(scale(w, a, b))
                   for a in range(1, 5) for b in range(1, 5))


def main():
    quartets()
    extras()
    companion()
    exceptions = exceptional()
    rows = {9: [], 11: []}
    for line in sys.stdin:
        if line.startswith('pair'):
            name, *names = line.split()
            rows[int(name[4:])].append(list(map(parse, names)))
    for n, fibers in rows.items():
        if n == 11 and not fibers:
            continue
        assert Counter(map(len, fibers)) == ({2: 64} if n == 9 else {2: 176, 13: 16})
        unresolved = set()
        sizes, radii = Counter(), Counter()
        for t, *others in fibers:
            for u in others:
                if key(t, u) in exceptions:
                    assert len(others) == 1
                    unresolved.add(key(t, u))
                    continue
                roots = min((proof(t, u), tuple(inv(r) for r in reversed(proof(u, t)))),
                            key=lambda a: (max(map(len, a)), len(a)))
                check(mu(t)+inv(mu(u)), roots)
                sizes[len(roots)] += 1
                radii[max(map(len, roots))] += 1
        assert unresolved == (set() if n == 9 else exceptions)
        assert (sizes.total(), max(sizes), max(radii)) == ((64, 7, 15) if n == 9 else (352, 7, 43))
        print(n, 'proved', sizes.total(), 'unresolved', len(unresolved),
              'max factors', max(sizes), 'max radius', max(radii))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    main()
