# research/burnside-factors/SinglePair.py
"""A single row-one paired equation gives all common powers and both orders."""
from FirstBridge import inv, rotate, seed, spell, rows, canon


def reduce_word(w):
    s = []
    for c in w:
        assert c in 'uvUV'
        mark = c.lower()
        m = 1 if c == mark else 4
        if s and s[-1][0] == mark:
            m = (m + s.pop()[1]) % 5
        if m:
            s.append((mark, m))
    while len(s) > 1 and s[0][0] == s[-1][0]:
        mark, m = s.pop()
        m = (m + s[0][1]) % 5
        if m:
            s[0] = (mark, m)
        else:
            s.pop(0)
    assert s and len(s)%2 == 0
    return s


def strict(w):
    s = reduce_word(w)
    r = [(f, 5-m) for f,m in s[::-1]]
    return min(tuple(m for f,m in rotate(t,j))
               for t in (s,r) for j in range(len(t)) if t[j][0] == 'u')


def turn(s, i, p=None):
    v = list(zip('uv' * (len(s)//2), s))
    r = rotate(v, i if i >= 0 else -i-1)
    w = ''.join(f*m for f,m in r[:p])
    return w if i >= 0 else inv(w)


def derive(start, trace):
    states = [start]
    for line in trace.splitlines():
        op, *rest = line.split()
        if op == 'P':
            a, i, p = map(int, rest)
            w = inv(turn(states[a],i,p))*5 + turn(states[a],i)
        else:
            assert op == 'L'
            a, i, b, j = map(int, rest)
            w = inv(turn(states[b],j)) + turn(states[a],i)
        states.append(strict(w))
    return states


def check(trace):
    states = derive(seed, trace)
    expected = {strict(spell(seed).translate(str.maketrans({'u':a*k, 'v':b*k})))
                for a,b in ('uv','vu') for k in range(1,5)}
    print('Orientations',len(expected),'steps',len(states)-1)
    assert expected <= set(states)


check("""\
P 0 17 4
P 0 15 2
L 1 -5 2 -5
P 0 0 2
P 4 9 2
P 5 18 2
P 6 20 4
L 5 13 0 -3
P 4 4 2
P 9 8 2
L 8 14 10 -18
L 7 13 11 15
P 12 17 8
P 5 13 2
P 14 22 2
P 9 18 2
P 16 2 4
L 15 -4 17 -10
L 13 1 18 19
P 0 9 2
P 20 21 4
P 0 14 2
L 21 -7 22 -7
P 23 10 4
P 20 14 2
P 25 18 2
P 22 20 4
L 26 1 27 17
L 24 -1 28 5
P 29 5 8
P 0 7 2
P 31 16 2
P 32 22 4
L 26 -10 33 -10
L 24 -1 34 -25
L 30 7 35 -21
""")


def check_more(s, t, trace):
    states = derive(canon(rows[s]), trace)
    assert canon(spell(states[-1])) == canon(rows[t])
    print("Fixed pair", s, t, len(states)-1)


check_more(1935,1,"""\
P 0 0 2
P 1 21 2
P 0 12 6
L 2 4 3 6
P 4 23 4
P 0 5 2
P 6 14 6
P 6 12 2
L 7 8 8 -2
L 5 -7 9 -7
P 10 9 6
P 11 8 2
P 9 11 4
L 13 -7 5 -7
P 14 18 2
L 12 -3 15 -19
""")
check_more(233,1935,"""\
P 0 19 6
P 1 0 2
P 0 10 4
P 0 0 2
L 3 9 4 7
L 2 -3 5 -19
""")
