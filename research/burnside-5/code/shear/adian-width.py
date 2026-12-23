"""codex-8e3d, #732. Necessary class-two profiles for Adian U,V fillings.
Run with Python 3.10+ and assertions on. All linear algebra is over F_5.
"""
from collections import Counter, defaultdict
from itertools import product

if not __debug__:
    raise RuntimeError("Enable assertions")


def inv(w):
    return w[::-1].swapcase()


def comm(g, h):
    return inv(g) + inv(h) + g + h


def reduce_word(w):
    stack = []
    for c in w:
        if stack and stack[-1] == c.swapcase():
            stack.pop()
        else:
            stack.append(c)
    return ''.join(stack)


# S123 marks, then codex-2f29's two signed strings.
p = q = ['ab', 'aba', 'abba']
for _ in range(2):
    p, q = ([p[i] + q[(i+1)%3] + p[(i+2)%3] for i in range(3)],
            [q[(i+2)%3] + p[(i+1)%3] + q[i] for i in range(3)])
marks = dict(zip('abcde', [p[1]+inv(p[0]), p[2]+inv(p[0])] + [p[0]+x for x in q]))
marks.update({c.upper(): inv(x) for c, x in list(marks.items())})
strings = ['eccdBDBEEDbDAecBDcbDeDEEAEcddaEBDaCeADBED',
           'abEDBeAcEdadEBCaBabCDBBCBDaccbddBAeBebcdeAc']
targets = [reduce_word(''.join(marks[c] for c in w)) for w in strings]
assert list(map(len, targets)) == [1676, 1696]

# Coordinate index 1 followed by bits 0=a, 1=b. Append a positive
# letter from high to low degree. Solve (new)(1+X)=old upwards for A.
# Use a projection only. An equality would hold in every coordinate.
def keep(w):
    return w in ('00000', '11111') or all(w < w[j:] for j in range(1, len(w)))


coords = [i for i in range(32, 1024) if keep(bin(i)[3:])]
assert len(coords) == 121


def series(w, degree):
    top = 1 << degree
    v = [0]*(2*top)
    v[1] = 1
    for c in w:
        bit = int(c.lower() == 'b')
        sign = 1 if c.islower() else -1
        for j in (range(top-1, 0, -1) if sign == 1 else range(1, top)):
            k = 2*j + bit
            v[k] = (v[k] + sign*v[j]) % 5
    return v


def mag(w):
    v = series(w, 9)
    assert not any(v[2:32])
    return sum(v[j] << (4*i) for i, j in enumerate(coords))


# One nibble per field element. A digit sum s>=5 has bit 3 set
# after adding 3. No sum exceeds 8, hence no carry across digits.
N = 4*len(coords)
MASK = (1 << N)-1
ONES = ((1 << (N+4*32))-1)//15


def add(a, b):
    s = a + b
    return s - (((s + 3*ONES) & (8*ONES)) >> 3)*5


def multiples(x):
    y = add(x, x)
    return (0, x, y, add(y, x), add(y, y))


def solve(basis, x, tag=0):
    """Insert a tagged column. On dependence return its residual tag."""
    assert x <= MASK and tag < (1 << (4*32))
    x |= tag << N
    while x & MASK:
        j = ((x & -x).bit_length()-1) & -4
        c = (x >> j) & 15
        if j not in basis:
            u = multiples(x)
            basis[j] = tuple(u[(-i*pow(c, -1, 5)) % 5] for i in range(5))
            return None
        x = add(x, basis[j][c])
    return x >> N


def affine(point, directions):
    if not directions:
        yield point
        return
    for v in multiples(directions[-1]):
        yield from affine(add(point, v), directions[:-1])


# All marked relations with exponent vector proportional to that of V.
# H' H^5 starts at degree three, so multiplication adds through degree five.
# Close its generating commutators and fifths under conjugation differences.
def low(w):
    v = series(w, 5)
    assert not any(v[2:8])
    return sum(a << (4*j) for j, a in enumerate(v[8:]))


def marked():
    letters = [marks[c] for c in 'abcde']
    pending = [m*5 for m in letters]
    pending.extend(comm(m, n) for j, m in enumerate(letters) for n in letters[:j])
    span = {}
    while pending:
        w = pending.pop()
        if solve(span, low(w)) is None:
            pending.extend(comm(w, m) for m in letters)
    assert len(span) == 6
    roots = ['a' + 'b'*t for t in range(5)] + ['b']
    kernel = []
    for j, q in enumerate(roots):
        d = solve(span, low(q*5), 16**j)
        if d is not None:
            kernel.append(d)
    assert kernel == [0x011111, 0x100000]
    x = solve(span, multiples(low(targets[1]))[4])
    assert x is not None
    assert 0x441433 in affine(x, kernel)  # low nibble first, slope 0
    assert [(strings[1].count(c)-strings[1].count(c.upper())) % 5
            for c in 'abcde'] == [2, 1, 2, 2, 1]
    triples = {tuple(j for j in range(5) if (s >> (4*j)) & 15)
               for s in affine(x, kernel)}
    assert min(map(len, triples)) == 3
    assert {t for t in triples if len(t) == 3} == {(0, 1, 3), (2, 3, 4)}
    print("Nonzero marked charge requires at least three finite slopes")


marked()

# Fifth power through degree nine. Above the base and two cubic
# first differences only cubic second differences and linear
# changes at weights four and five are needed.
h = comm('a', 'b')
u, v = comm('a', h), comm(h, 'b')
wt4 = [comm('a', u), comm('a', v), comm(v, 'b')]
high = wt4 + [comm(t, w) for w in wt4 for t in 'ab'] + ['aaaaa','bbbbb']
data, full, dependencies = {}, {}, []
for t, prefix in enumerate(['a' + 'b'*j for j in range(5)] + ['b']):
    for i in range(5):
        base = mag((prefix + h*i)*5)

        def diff(extra):
            return add(mag((prefix + h*i + extra)*5), multiples(base)[4])

        linear = [diff(u), diff(v)]
        quadratic = [add(diff(r+s), multiples(add(linear[j], linear[k]))[4])
                     for j, k, r, s in [(0, 0, u, u), (0, 1, u, v), (1, 1, v, v)]]
        higher = [diff(w) for w in high]
        data[t, i] = multiples(base), linear, quadratic, higher
        # Track the four moments of each direction's class-two labels.
        tag = sum(i**j % 5 << (4*(4*t+j)) for j in range(4))
        for col, label in [(base, tag)] + [(z, 0) for z in linear+quadratic+higher]:
            d = solve(full, col, label)
            if d:
                dependencies.append(d)
basis, directions = {}, []
for tag in dependencies:
    if solve(basis, tag) is None:
        directions.append(tag)
assert len(directions) == 6


# Each four-moment block leaves five possible scale distributions
# among the five class-two labels. Its price counts nonzero slots.
choices = defaultdict(list)
for row in product(range(5), repeat=5):
    m = sum(sum(c*i**j for i, c in enumerate(row)) % 5 << (4*j) for j in range(4))
    choices[m].append([(i, c) for i, c in enumerate(row) if c])
for rows in choices.values():
    rows.sort(key=len)


def profiles(target, cap):
    point = solve(full, multiples(target)[4])
    assert point is not None
    expected = [1, 1, 3, 2, 3, 1] if cap == 10 else [3, 3, 4, 1, 4, 4]
    mixed_min = 100
    for v in affine(point, directions):
        assert [(v >> (16*t)) & 15 for t in range(6)] == expected
        options = [choices[(v >> (16*t)) & 65535] for t in range(6)]
        mixed_min = min(mixed_min, sum(len(r[0]) for r in options[1:5]))
        slack = cap - sum(len(r[0]) for r in options)
        if slack < 0:
            continue
        for rows in product(*[[s for s in r if len(s) <= len(r[0])+slack] for r in options]):
            if sum(map(len, rows)) <= cap:
                yield [(data[t, i], c) for t, row in enumerate(rows) for i, c in row]
    assert mixed_min == (5 if cap == 10 else 6)


def check(target, cap):
    counts, surviving, nullities = Counter(), Counter(), Counter()
    for slots in profiles(target, cap):
        counts[len(slots)] += 1
        # A new zero-sum slot would require two more factors.
        assert len(slots) >= cap - 1
        H, L, Q = {}, [], []
        residual = target
        for (base, linear, quadratic, higher), c in slots:
            residual = add(residual, base[-c])
            for w in higher:
                solve(H, w)
            L.extend(linear)
            Q.extend(quadratic)
        # Relax the quadratic coefficients, keeping tags for the linear terms.
        B = H.copy()
        for w in Q:
            solve(B, w)
        kernel = []
        for j, w in enumerate(L):
            d = solve(B, w, 1 << (4*j))
            if d is not None:
                kernel.append(d)
        point = solve(B, multiples(residual)[4])
        if point is None:
            continue
        surviving[len(slots)] += 1
        assert len(slots) == cap
        # Exactly one root per occupied slot. The two variables x,y
        # are its cubic exponents multiplied by its scale c.
        nullities[len(kernel)] += 1
        for z in affine(point, kernel):
            r = residual
            for j, ((base, linear, quadratic, higher), c) in enumerate(slots):
                x, y = (z >> (8*j)) & 15, (z >> (8*j+4)) & 15
                k = pow(c, -1, 5)
                factors = [x, y, 3*k*x*(x-c), k*x*y, 3*k*y*(y-c)]
                for col, coeff in zip(linear+quadratic, factors):
                    r = add(r, multiples(col)[-coeff % 5])
            assert solve(H.copy(), r) is None
    return dict(counts), dict(surviving), dict(nullities)


for name, word, cap, expected in zip(
        'UV', targets, (10, 11),
        [({9: 1, 10: 10}, {}, {}), ({10: 2, 11: 54}, {11: 48}, {2: 47, 3: 1})]):
    result = check(mag(word), cap)
    assert result == expected
    print(name, "profiles, linear survivors, nullities", result)
    print(name, "nonzero-vector roots required in the free group", cap+1)
