"""codex-8e3d, #390. Exact scalar and module checks for PrefixModule.md."""

from math import comb
from TwistedPowers import J, free, inv, theta, rho

if not __debug__:
    raise RuntimeError("Enable assertions")

t = "aabAB"
p, m = t + inv(theta(t)), free(inv(t) + theta(t))
assert p == "aabABaabABBAbbAbabaBAA" and m == "ABaBBabbaBAA"


def collect(w):
    i = 0
    letters = []
    for c in w:
        if c in "aA":
            i += 1 if c == "a" else -1
        else:
            assert c in "bB"
            letters.append((-i % 5, 1 if c == "b" else -1))
    return i % 5, letters


def h(j):
    return 1+j*j


def ell(j):
    return 3*j+4*j*j+3*j**3


def moments(w):
    i, r = collect(w)
    assert i == 0
    return [sum(s*j**k for j, s in r) % 5 for k in range(4)]


def norm(f):
    return [sum(comb(i, n)*sum(f(-j) for j in range(1, i+1))
                for i in range(5)) % 5 for n in range(4)]


def quad(w, d):
    def H(k):
        return k**d

    def entry(j, k):
        return h(j)*H(k) + ell(j)*(H(k-3)-2*H(k-2)+2*H(k-1)-H(k))

    _, r = collect(w)
    return sum((entry(k, k) if u < 0 else 0)
               + sum(s*u*entry(j, k) for j, s in r[:i])
               for i, (k, u) in enumerate(r)) % 5


def scalars():
    assert list(map(moments, (p, m))) == [[2,4,3,2], [3,4,2,0]]
    for f in (h, ell):
        for w in (p, m):
            assert sum(s*f(j) for j, s in collect(w)[1]) % 5 == 0
    assert norm(h) == [0,3,2,3] and norm(ell) == [2,1,4,0]
    assert [(norm(h)[i]+sum(norm(ell)[:i])) % 5 for i in range(4)] == [0]*4
    assert [norm(lambda k: k**d)[0] for d in range(4)] == [0,0,0,4]
    rels = (theta(p)+inv(p), rho(p)+p, theta(m)+inv(m))
    assert all(moments(w) == [0]*4 for w in rels)
    for w in rels:
        assert all(sum(s for j, s in collect(w)[1] if j == i) % 5 == 0
                   for i in range(5))
    rows = [[quad(w, d) for d in range(3)] for w in rels]
    assert rows == [[3,4,2], [1,3,0], [2,0,3]]
    a, b, c = rows
    det = sum(a[i]*(b[(i+1)%3]*c[(i+2)%3]-c[(i+1)%3]*b[(i+2)%3])
              for i in range(3))
    assert det % 5 == 3
    for sigma, table in (
        (theta, [[0,3,0,0,0], [0,1,2,0,0], [0,2,1,1,0]]),
        (rho, [[0,0,0,0,0], [0,2,0,0,0], [0,0,1,0,0]]),
    ):
        for k in range(3):
            values = [moments(sigma("a"*i) + "A"*i)[k] for i in range(5)]
            assert [sum((-1)**(n-i)*comb(n, i)*values[i] for i in range(n+1)) % 5
                    for n in range(5)] == table[k]
    print("Linear norms, symmetry differences and quadratic rows verified")


def vec(*terms):
    return tuple(sum(u*v[i] for u, v in terms) % 5 for i in range(8))


I = [tuple(int(i == k) for k in range(8)) for i in range(8)]
e, y = I[0], I[4]


def shift(v, i):
    return tuple(sum(comb(i % 5, k)*v[d-k] for k in range(d % 4+1)) % 5
                 for d in range(8))


def prefix(w):
    a, r = collect(w)
    u = sum(s*h(j) for j, s in r)
    v = sum(s*ell(j) for j, s in r)
    return shift((1, 0, 0, 0, u, v, v, v), a)


def differences(values):
    return [vec(*[((-1)**(n-i)*comb(n, i), values[i]) for i in range(n+1)])
            for n in range(len(values))]


Q = differences([vec((1, prefix("a"*i + "b")), (-1, shift(e, i)))
                 for i in range(5)])
assert Q[4] == vec()
assert [v[4:] for v in Q[:4]] == [(1,0,0,0), (1,0,1,1), (2,1,1,2), (0,3,3,3)]


def apply(v, matrix):
    return vec(*zip(v, matrix))


def act(v, w):
    for c in w:
        if c in "aA":
            v = shift(v, 1 if c == "a" else -1)
        else:
            assert c in "bB"
            v = vec((1, v), (1 if c == "b" else -1, apply(v[:4], Q[:4])))
    return v


def symmetry(sigma, sign):
    values = [vec((sign, act(e, sigma("a"*i)))) for i in range(4)]
    return differences(values) + I[4:]


def checks():
    twist, flip = symmetry(theta, 1), symmetry(rho, -1)
    assert [act(e, theta("a"*i))[4] for i in range(5)] == [0,0,1,4,0]
    for v in I:
        for sigma, S in ((theta, twist), (rho, flip)):
            for g in "ab":
                assert apply(act(v, g), S) == act(apply(v, S), sigma(g))
        for word in ([twist]*5, [flip]*2, [flip, twist]*2):
            u = v
            for S in word:
                u = apply(u, S)
            assert u == v
        for i in range(5):
            for m0 in [""] + ["A"*j + "b" + "a"*j for j in range(5)]:
                w = "a"*i + m0
                assert vec(*[(1, act(v, w*k)) for k in range(5)]) == vec()
        assert act(v, J) == v
    for w in p, m:
        assert act(e, w) == prefix(w) == e
    for i in range(5):
        for j in range(5):
            w = "a"*i + "b" + "a"*j
            assert act(e, w) == prefix(w)
    print("Both symmetries, five-term norms and the two tests verified")
    for d in range(9):
        for u in I[d:]:
            assert all(not any(act(u, g)[:d]) for g in "ab")
            assert all(not any(apply(u, S)[:d]) for S in (twist, flip))
        orbit = {e[:d]}
        queue = list(orbit)
        for u in queue:
            for g in "ab":
                v = act(u+(0,)*(8-d), g)[:d]
                if v not in orbit:
                    orbit.add(v)
                    queue.append(v)
        cuts = {prefix(J[:i])[:d] for i in range(len(J))}
        assert cuts <= orbit
        assert len(orbit) == [1,1,5,5,5,25,125,125,125][d]
        assert len(cuts) == [1,1,3,3,3,15,30,30,30][d]
        print("rank", d, "orbit", len(orbit), "cuts", len(cuts))


if __name__ == "__main__":
    scalars()
    checks()
