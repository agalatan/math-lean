# codex-8e3d, #622. The charges subagent supplied the action and cochain.
"""Compute the index-125 stabilizer's mod-five abelianization."""
from collections import deque
from itertools import product
from pathlib import Path
from runpy import run_path

points = list(product(range(5), repeat=3))
origin = (0, 0, 0)
roots = ['x', 'y', 'xy', 'xyy', 'xYY', 'xxy', 'xxYY']


def step(v, c):
    i, j, k = v
    if c == 'x':
        return (i+1) % 5, j, (k+j) % 5
    assert c == 'y'
    return i, (j+3*(i-2)**2) % 5, (k+j+(0, 3, 3, 2, 2)[i]) % 5


def cost(i, j, k):
    return (2+i+2*i**3+4*i**4 + (4*i+4*i**3+2*i**4)*j
            + (4+i)*j*j + (3+4*i+3*i**3)*k) % 5


edges = [(v, c) for v in points for c in 'xy']
forward = {e: step(*e) for e in edges}
reverse = {(w, c.upper()): v for (v, c), w in forward.items()}
assert len(reverse) == len(edges)
indices = {e: i for i, e in enumerate(edges)}
cochain = [cost(*v) if c == 'y' else 0 for v, c in edges]


def walk(v, word):
    row = [0]*len(edges)
    for c in word:
        if c in 'xy':
            row[indices[v, c]] += 1
            v = forward[v, c]
        else:
            v = reverse[v, c]
            row[indices[v, c.lower()]] -= 1
    return v, [a % 5 for a in row]


def loop(v, word):
    w, row = walk(v, word)
    assert w == v
    return row


def value(row):
    return sum(a*b for a, b in zip(cochain, row, strict=True)) % 5


def extend(basis, row):
    row = row.copy()
    for i, a in enumerate(row):
        if not a:
            continue
        if i not in basis:
            basis[i] = [(b*pow(a, -1, 5)) % 5 for b in row]
            return
        row[:] = [(b-a*c) % 5 for b, c in zip(row, basis[i], strict=True)]


def h_generators():
    source = run_path(str(Path(__file__).with_name('adian-cover.py')))
    pairs = source['words']()
    inv_af = pairs[0][::-1].upper()
    return [pairs[3]+inv_af, pairs[6]+inv_af, *pairs[:3]]


def perimeter(word):
    return [loop(v, word*5) for v in points]


marks = ['yxyyXy', 'yXXyxx', 'XXyxyx', 'yxxyXXY']


def vector(row):
    def functions(i, j, k):
        return [1, i, i**3, i**4+2*i*j+(i+3)*k, cost(i, j, k)]
    result = [0]*5
    for (v, c), a in zip(edges, row, strict=True):
        if c == 'y' and a:
            result = [(r+a*b) % 5 for r, b in zip(result, functions(*v), strict=True)]
    return result


def short_words():
    for n in range(1, 7):
        for letters in product('xXyY', repeat=n):
            w = ''.join(letters)
            if any(w[k-1] == w[k].swapcase() or
                   (k >= 2 and w[k] == w[k-1] == w[k-2]) for k in range(1, n)):
                continue
            if walk(origin, w)[0] == origin:
                yield w


def canonical(w):
    return min(q[n:]+q[:n] for q in (w, w[::-1].swapcase()) for n in range(len(w)))


def scan_roots():
    for n in range(1, 7):
        for letters in product('xyXY', repeat=n):
            w = ''.join(letters)
            if any(w[k-1] == w[k].swapcase() or
                   (n > 2 and w[k] == w[k-1] == w[k-2]) for k in range(n)):
                continue
            if w == canonical(w) and w not in (w+w)[1:-1]:
                yield w


def check_leading_terms():
    # Arithmetic in the proof, with /2,/3,/4 written as *3,*2,*4.
    for a, b, f, i in product(range(5), repeat=4):
        e = f + b*(b-1)*3
        eta = 3*b + 6*f
        delta = 6*f + 3*(a*b-f+b*(b-1)*3)
        j3 = b*a*a
        j2 = (a*(6*b*i+eta)-3*j3)*3
        k4 = ((a+b)*j3+2*b*a**3)*4
        k3 = ((a+b)*j2+a*a*(6*b*i+delta)-6*k4)*2
        total = b*b*a**4 + (2*b+e)*a*j3 + (b*i+3*b+f)*k4 + b*a*k3
        assert total % 5 == 0


def index(generators, tests):
    # Adapted from adian-descent.py, initializing the marked loops at 0.
    # Every name denotes a true coset. Each edge represents a known equality.
    parent, tab, queue = [], [], deque()
    letters = 'xXyY'
    scans = {a: set() for a in letters}
    for w in [r*5 for r in tests]:
        for v in (w, w[::-1].swapcase()):
            for i, t in enumerate(v):
                scans[t].add(v[i+1:]+v[:i])

    scans = {a: sorted(v) for a, v in scans.items()}

    def new():
        n = len(tab)
        assert n < 30000
        tab.append({})
        parent.append(n)
        return n

    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a

    def follow(a, t):
        b = tab[find(a)].get(t)
        return None if b is None else find(b)

    def equate(a, b):
        a, b = sorted((find(a), find(b)))
        if a != b:
            parent[b] = a
            for t, c in tab[b].items():
                queue.append((a, t, c))

    def link(a, t, b):
        queue.append((a, t, b))
        while queue:
            i, s, j = queue.popleft()
            i, j = find(i), find(j)
            if not s:
                equate(i, j)
                continue
            v = s.swapcase()
            f, r = follow(i, s), follow(j, v)
            if f is not None:
                equate(f, j)
                continue
            if r is not None:
                equate(r, i)
                continue
            tab[i][s], tab[j][v] = j, i
            # A relator s w at i gives j w = i. Fill at most one gap.
            for w in scans[s]:
                p, q, lo, hi = j, i, 0, len(w)
                while lo < hi and (k := follow(p, w[lo])) is not None:
                    p, lo = k, lo + 1
                while lo < hi and (k := follow(q, w[hi-1].swapcase())) is not None:
                    q, hi = k, hi - 1
                if hi-lo <= 1:
                    queue.append((p, w[lo:hi], q))

    base = new()
    for w in generators:
        a = base
        for t in w[:-1]:
            if follow(a, t) is None:
                link(a, t, new())
            a = follow(a, t)
        link(a, w[-1], base)
    pos = 0
    while pos < len(tab):
        if find(pos) == pos:
            for t in letters:
                if follow(pos, t) is None:
                    link(pos, t, new())
        pos += 1
    final = set(map(find, range(len(tab))))
    for a in final:
        for t in letters:
            b = follow(a, t)
            assert b in final and follow(b, t.swapcase()) == a
    return len(tab), len(final)

if __name__ == '__main__':
    seen = {origin}
    stack = [origin]
    while stack:
        v = stack.pop()
        for c in 'xy':
            w = forward[v, c]
            if w not in seen:
                seen.add(w)
                stack.append(w)
    assert len(seen) == 125
    cycles = len(edges)-len(points)+1
    basis = {}
    ranks = []
    for q in roots:
        for row in perimeter(q):
            assert not value(row)
            extend(basis, row)
        ranks.append(len(basis))
    print('ranks:', ranks)
    assert ranks == [25, 49, 74, 97, 111, 119, 121]
    h = [loop(origin, w) for w in h_generators()]
    print('character:', list(map(value, h)))
    assert list(map(value, h)) == [0, 1, 0, 0, 0]
    for row in h:
        extend(basis, row)
    assert len(basis) == cycles == 126
    print('cycle rank after H:', len(basis))
    for a, b, c, d in product(range(1, 5), repeat=4):
        word = 'x'*a + 'y'*b + 'x'*c + 'y'*d
        expect = 2*(a-c)*b*d*(b-d) % 5 if (a+c) % 5 else 0
        assert {value(w) for w in perimeter(word)} == {expect}
    print('checked four-syllable charge at all 125 points')
    hrows = [vector(row) for row in h]
    print('H loop values:', hrows)
    rank = {}
    for z in hrows:
        extend(rank, z)
    assert len(rank) == 5
    check_leading_terms()
    checks = list(short_words())
    print('short stabilizer elements:', checks)
    assert set(checks) == set(marks[:3] + [w[::-1].swapcase() for w in marks[:3]])
    for w in marks:
        loop(origin, w)
    tests = list(scan_roots())
    names, final = index(marks, tests)
    print('roots, names, final cosets:', len(tests), names, final)
    assert final == 125
