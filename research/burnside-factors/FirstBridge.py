# research/burnside-factors/FirstBridge.py
"""A certificate of the row-one implication on any pair, using both
orders and all common unit powers of the pair. All steps are in exponent
five. This checker uses no finite model. Zero-based line 0 is the seed.
"""
import csv
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertions")


def inv(s):
    return s[::-1].swapcase()


def comm(x, y):
    return inv(x) + inv(y) + x + y


def rotate(s, i):
    assert 0 <= i < len(s)
    return s[i:] + s[:i]


def norm(w):
    # Alternating syllables in C5 * C5. Cyclic reduction preserves the
    # identity test. An even-length sequence permits either starting mark.
    syll = []
    for c in w:
        assert c in 'uvUV'
        mark = c.lower()
        m = 1 if c == mark else 4
        if syll and syll[-1][0] == mark:
            m = (m + syll.pop()[1]) % 5
        if m:
            syll.append((mark, m))
    while len(syll) > 1 and syll[-1][0] == syll[0][0]:
        mark, m = syll.pop()
        m = (m + syll[0][1]) % 5
        if m:
            syll[0] = (mark, m)
        else:
            syll.pop(0)
    assert syll and len(syll) % 2 == 0
    return tuple(m for mark, m in syll)


def canon(w):
    s = norm(w)
    return min(tuple(m*k % 5 for m in rotate(t, i))
               for t in (s, s[::-1]) for i in range(len(t)) for k in range(1, 5))


def spell(s):
    return ''.join('uv'[j % 2] * m for j, m in enumerate(s))


def power(s, i, p):
    s = rotate(s, i)
    assert 0 < p <= len(s)
    return canon(inv(spell(s[:p])) * 5 + spell(s))


def orient(s, i):
    # An offset -j-1 denotes left rotation by j and then reversal.
    t = rotate(s, i) if i >= 0 else rotate(s, -i-1)[::-1]
    k = pow(t[0], -1, 5)
    return spell(tuple(m*k % 5 for m in t))


def paired(r):
    def side(key):
        bits = r[key+'_vw']
        assert bits.replace('v', 'ab').replace('w', 'ba') == r[key+'_ab']
        return bits.translate(str.maketrans('vw', 'uv'))
    return side('left') + inv(side('right'))


with (Path(__file__).resolve().parent.parent / 'burnside-infinity/shlepkin/Shlepkin-89.csv').open() as f:
    rows = {int(r['catalogue_id']): paired(r) for r in csv.DictReader(f)}
assert rows[1] == 'uvvuuvuuuvuuvvu' + inv('vvvuvuvvvuvuvvv')
assert {(w.count('u')-w.count('U'), w.count('v')-w.count('V'))
        for w in rows.values()} == {(-5,5), (0,0), (5,-5)}
seed = canon(rows[1])
assert seed == tuple(map(int, '111311134334243343'))
assert canon(rows[2036]) == canon(rows[1998])
alt = power(canon(rows[1998]), 6, 4)
assert alt == canon(spell(seed).replace('v','V'))
assert alt == canon(rows[1].translate(str.maketrans('vV', 'Vv')))

trace = """\
P 0 9 2
P 1 5 2
P 2 5 4
P 0 0 4
L 3 8 4 10
P 5 0 6
L 6 8 0 -12
P 7 24 2
L 8 1 0 0
P 0 0 2
L 9 -10 10 -10
P 10 4 2
L 11 -6 12 -10
L 7 -7 3 21
L 14 -6 1 15
P 15 5 6
L 13 4 16 7
P 4 2 2
P 18 17 2
L 17 1 19 -17
P 20 15 4
P 21 21 2
P 4 6 2
L 9 -9 23 -9
P 24 12 6
P 4 9 2
L 25 1 26 -12
P 0 7 2
P 28 4 4
P 29 0 2
L 27 7 30 9
P 31 3 2
P 10 19 2
P 33 11 2
L 32 -3 34 -12
P 35 11 2
P 36 19 2
L 22 -9 37 -23
"""
laws = [seed]
for line in trace.splitlines():
    op, *args = line.split()
    if op == 'P':
        a, i, p = map(int, args)
        result = power(laws[a], i, p)
    else:
        assert op == 'L'
        a, i, b, j = map(int, args)
        result = canon(inv(orient(laws[b], j)) + orient(laws[a], i))
    laws.append(result)

p = 'Uv'
q = comm(p, 'u')
e = comm(q, p)
target = comm(e, p + e + inv(p))
assert laws[-1] == canon(target) == tuple(map(int, '1131141311324424144244'))
print('Rows 1, 1998, 2036. Steps', len(laws)-1, 'maximum syllables', max(map(len, laws)))


def F(k):
    u, v = "u"*k, "v"*k
    x, y = u + inv(v), inv(v) + u
    return x + y + inv(x) + inv(y)


code = tuple(map(int, "1122121311344334342442"))
for j in range(1, 5):
    k = (2*j) % 5
    assert canon(F(j) + F(k) + inv(F(j)) + inv(F(k))) == code
for i in [250, 251, 1859, 1893]:
    assert canon(rows[i]) == code
print("Rows 250, 251, 1859 and 1893 all give the same four-cycle law")


def plain(w):
    s = []
    for m in w:
        if s and s[-1] == m.swapcase():
            s.pop()
        elif len(s) >= 2 and s[-1] == s[-2] == m:
            s[-2:] = [m.swapcase()]*2
        else:
            s.append(m)
    return ''.join(s)


for i, word in enumerate(('uVVuvUUv','uuvuuvvuvv','vvuvvuuvuu','vUUvuVVu'),1):
    # F3 and F4 are the inverses of the displayed partners.
    expected = word if i <= 2 else inv(word)
    assert plain(F(i)) == expected, (i, plain(F(i)), expected)
