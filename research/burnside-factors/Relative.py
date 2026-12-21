# research/burnside-factors/Relative.py
"""Extract actual free products from the FirstBridge.py certificate."""
from FirstBridge import rows, laws, trace, inv, target, rotate
from functools import lru_cache


def free(w):
    s = []
    for c in w:
        if s and s[-1] == c.swapcase():
            s.pop()
        else:
            s.append(c)
    return ''.join(s)


def conjugate(h, factors):
    return [(free(h + a), b, m) for a, b, m in factors]


def reverse(factors):
    return [(a, inv(b), m) for a, b, m in factors[::-1]]


def value(fs):
    return free(''.join(a + b*m + inv(a) for a, b, m in fs))


def reduce(w):
    # w = value(fs) h v h^{-1} in F.
    fs, h, v = [], '', free(w)
    while v:
        if v[0] == inv(v[-1]):
            h = free(h + v[0])
            v = v[1:-1]
            continue
        if len(v) < 3:
            break
        i = next((i for i in range(len(v)) if (v+v)[i:i+3] == v[i]*3), None)
        if i is None:
            break
        h = free(h + v[:i])
        v = rotate(v, i)
        fs.append((h, v[0], 5))
        v = free(inv(v[0])*2 + v[3:])
    assert free(value(fs) + h + v + inv(h)) == free(w)
    return fs, h, v


def signed(s, k, swap):
    def letter(i, m):
        mark = 'uv'[(i+swap) % 2]
        return mark*m if m < 3 else inv(mark)*(5-m)
    return ''.join(letter(i, k*m % 5) for i, m in enumerate(s))


def oriented(s, i):
    t = rotate(s, i) if i >= 0 else rotate(s, -i-1)[::-1]
    return tuple(m*pow(t[0], -1, 5) % 5 for m in t)


ops = [None] + [list(map(int, line.split()[1:])) for line in trace.splitlines()]


def arguments(n, k, swap):
    if n == 0:
        u, v = signed([1, 1], k, swap)[0], signed([1, 1], k, swap)[-1]
        z = min(k, 5-k)
        w = rows[1].translate(str.maketrans({'u': u*z, 'v': v*z, 'U': inv(u)*z, 'V': inv(v)*z}))
        return [(None, w, 1)]
    if len(ops[n]) == 3:
        a, i, p = ops[n]
        r = rotate(laws[a], i)
        return [(None, inv(signed(r[:p], k, swap)), 5), (a, signed(r, k, swap), 1)]
    a, i, b, j = ops[n]
    u = signed(oriented(laws[a], i), k, swap)
    v = signed(oriented(laws[b], j), k, swap)
    return [(b, inv(v), 1), (a, u, 1)]


@lru_cache(None)
def derive(n, goal):
    result = []
    for k in (1, 2, 3, 4):
        for swap in (0, 1):
            args = arguments(n, k, swap)
            raw = ''.join(w*m for _, w, m in args)
            fs, h, v = reduce(raw)
            for sign in (1, -1):
                t = v if sign == 1 else inv(v)
                i = (t + t).find(goal)
                if i < 0 or len(t) != len(goal):
                    continue
                out = reverse(fs)
                for parent, w, m in args:
                    out += [('', w, m)] if parent is None else derive(parent, w)
                if sign == -1:
                    out = reverse(out)
                out = conjugate(inv(h + t[:i]), out)
                assert value(out) == free(goal)
                result.append(out)
    return min(result, key=lambda x: (len(x), sum(len(a)*2+len(b) for a,b,_ in x)))


def final():
    fs,h,v = reduce(target)
    ans = fs + conjugate(h, derive(len(laws)-1, v))
    assert value(ans) == free(target)
    print('Seed copies', sum(m == 1 for a,b,m in ans), 'fifth powers', sum(m == 5 for a,b,m in ans))
    return ans


def ambient(w):
    return free(w.translate(str.maketrans({'u':'y','v':'Xyx','U':'Y','V':'XYx'})))


def check(fs):
    # Rebuild the 16 allowed oriented seeds directly in the free group.
    seeds = set()
    for y in ('y', 'Y', 'yy', 'YY'):
        for u,v in ((y,'X'+y+'x'), ('X'+y+'x',y)):
            t = free(rows[1].translate(str.maketrans({'u':u,'U':inv(u),'v':v,'V':inv(v)})))
            seeds.update([t, inv(t)])
    words = []
    for a,b,m in fs:
        h, w = ambient(a), ambient(b)
        if m == 5:
            words.append(free(h + w + inv(h))*5)
        else:
            assert m == 1 and w in seeds
            words.append(h + w + inv(h))
    result = free(''.join(words))
    assert result == 'XYYxyXyxYXyxYYXyxyXYYxyyXYxYXyyxYXyxYXYxyyXYxYXyxy'
    other = 'xYXyxyXYYxyXyxYXyxYYXyxyXYYxyyXYxYXyyxYXyxYXYxyyXY'
    assert rotate(other, 6) == result
    assert len(fs) == 292 and sum(m == 5 for _,_,m in fs) == 272
    print('Free product verified. Length', len(result))


if __name__ == '__main__':
    check(final())
