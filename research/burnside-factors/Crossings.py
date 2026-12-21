# research/burnside-factors/Crossings.py
# codex-2127, #275. Run with Python 3, assertions enabled.
from itertools import product

if not __debug__:
    raise RuntimeError("Enable assertions")

# Augmentation parts only. A binary index 1w stands for monomial w (0=u, 1=t).
def add(*args):
    out = {}
    for a in args:
        for i, n in a.items():
            out[i] = (out.get(i, 0) + n) % 5
    return {i: n for i, n in out.items() if n}


def neg(a):
    return {i: 5-n for i, n in a.items()}


def times_alg(a, b, limit=512):
    out = {}
    for j, t in b.items():
        d = 1 << (j.bit_length()-1)
        for i, s in a.items():
            k = i*d+j-d
            if k < limit:
                out[k] = (out.get(k, 0)+s*t) % 5
    return {i: n for i, n in out.items() if n}


def mul(*args, limit=512):
    r = {}
    for a in args:
        r = add(r, a, times_alg(r, a, limit))
    return {i: n for i, n in r.items() if i < limit}


def power(a, n):
    return mul(*([a]*n))


def inverse(a, limit=512):
    out = {}
    m = {i: n for i, n in neg(a).items() if i < limit}
    for _ in range(limit.bit_length()-2):
        out = add(m, times_alg(m, out, limit))
    return out


def comm(a, b):
    return mul(inverse(a), inverse(b), a, b)


def cross(p, u, limit=512):
    # q-p = u^-1 (p u - u p), with p,u denoting group elements here.
    def bracket(a, b):
        return add(times_alg(a, b, limit), neg(times_alg(b, a, limit)))
    assert limit >= 128
    p = {i:n for i,n in p.items() if i < limit//8}
    u = {i:n for i,n in u.items() if i < limit//16}
    y = bracket(p, u)
    delta = add(y, times_alg(inverse(u, limit//32), y, limit))
    z = bracket(p, delta)
    # x-1 = (p q - q p) p^-1 q^-1. Only degrees <= limit degree minus 5
    # of the last factors matter for p of weight >= 2.
    cut = limit//32
    tail = mul(inverse(p, cut), inverse(add(p, delta), cut), limit=cut)
    return add(z, times_alg(z, tail, limit))


piv = {}


def reduce(row):
    row = row.copy()
    for i in sorted(piv):
        if i in row:
            d = row[i]
            for j, n in piv[i].items():
                row[j] = (row.get(j, 0) - d*n) % 5
                if not row[j]:
                    del row[j]
    return row


def close(row):
    row = reduce(row)
    if row:
        i = min(row)
        assert i >= 32
        d = pow(row[i], -1, 5)
        piv[i] = {j: d*n % 5 for j, n in row.items()}
        if i < 256:
            for a in (u, t):
                right = add(row, times_alg(row, a))
                close(add(right, times_alg(inverse(a), right)))


u, t = {2: 1}, {3: 1}
h = comm(u, t)
c, d = comm(h, u), comm(h, t)
for a in [t] + [mul(u, power(t, i)) for i in range(5)]:
    for b in [{}, c, d, comm(c, u), comm(c, t), comm(d, t)]:
        close(power(mul(a, b), 5))
assert len(piv) == 51

v = mul(inverse(t), u, t)
p = mul(u, inverse(v))
z = comm(p, u)
w = comm(z, u)
x = cross(p, u)
q = mul(inverse(u), p, u)
assert x == mul(p, q, inverse(p), inverse(q))
assert [min(reduce(a)).bit_length()-1 for a in
        (p, z, w, x, comm(x, u), comm(x, p), comm(x, z))] == [2,3,4,5,6,7,8]
for a, b, weight in [(u,t,6), (z,comm(p,t),8)]:
    first, second = [min(reduce(comm(x,g))) for g in (a,b)]
    assert first != second and first.bit_length() == second.bit_length() == weight+1


# Coordinates p^r u^s z^t where z = p^-1 u^-1 p u.
def times(*args):
    r = s = t = 0
    for a, b, c in args:
        r, s, t = (r+a) % 5, (s+b) % 5, (t+c-s*a) % 5
    return r, s, t


def inv(a):
    return times(a, a, a, a)


def color(a):
    r, s, t = a
    assert s in (1, 4)
    return (t-2*r if s == 1 else t+r-3) % 5


def signature(a, limit):
    return {i: n for i, n in reduce(a).items() if i < limit}


assert signature(comm(w, u), 64) == {}
W = [power(w,m) for m in range(5)]
Z = [power(z,n) for n in range(5)]
edges = set()
marks = set()
for i, j, k in product(range(1,5), range(5), (1,4)):
    # P' = p^i z^l w^m up to weight 5. u' = p^j u^k z^n up to weight 4.
    target = power(x, i*i*k % 5)
    b = mul(power(p,j), power(u,k))
    for l in range(5):
        a = mul(power(p,i), power(z,l))
        if signature(cross(a,b,128),128) != signature(target,128):
            continue
        for m, n in product(range(5), repeat=2):
            A, B = mul(a, W[m], limit=32), mul(b, Z[n], limit=16)
            if signature(cross(A,B,256),256) != signature(target,256):
                continue
            P, U = (i,0,l), (j,k,n)
            marks.add((P,U))
            V = times(inv(P), U)
            S = times(P, inv(V), U)
            G = times(U, U, V, V)
            for left, right in [(G,U), (inv(V),inv(G))]:
                for suffix in [(0,0,0), inv(S)]:
                    a1, a2 = times(left, suffix), times(right, suffix)
                    assert color(a1) == color(a2)
                    edges.add(tuple(sorted((a1,a2))))

assert len(marks) == 40 and len(edges) == 80
print(len(piv), "pivots,", len(marks), "projected markings,", len(edges), "edges")
U, V = (0,1,0), (4,1,0)
assert [color(a) for a in (U,inv(U),inv(V))] == [0,2,4]
print("u, inverse u, inverse v have colors 0, 2, 4")

# Conjugate markings in the full group. Positions of the leading terms
# in each successive linear comparison of Section 4.
g = comm(p, t)
assert len({(P[0], U[0], U[1]) for P,U in marks}) == 40
def leading(row, degree):
    i = min(reduce(row))
    assert i.bit_length() == degree + 1
    return i


def variation(a, b, degree):
    return leading(add(cross(mul(p,a), mul(u,b)), neg(x)), degree)


fifth = [leading(a,5) for a in (x, cross(p,t))]
sixth = [variation(a,{},6) for a in (z,g)]
seventh = ([variation(a,{},7) for a in (comm(z,t),comm(g,t))]
           + [variation({},b,7) for b in (z,g)])
assert not signature(add(cross(mul(p,w),u),neg(x)),256)
for row in (fifth, sixth, seventh):
    assert len(set(row)) == len(row)
print("Leading positions for ambient conjugate markings:", fifth, sixth, seventh)
