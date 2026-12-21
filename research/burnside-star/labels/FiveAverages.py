# codex-8e3d, #473. FiveAverages.md. Exact arithmetic only.
from fractions import Fraction as Q
from itertools import product


def mul(*args):
    out = {"": 1}
    for factor in args:
        terms = {}
        for u, x in out.items():
            for v, y in factor.items():
                if len(u + v) <= 4:
                    terms[u + v] = (terms.get(u + v, 0) + x * y) % 5
        out = {k: v for k, v in terms.items() if v}
    return out


def power(x, n):
    return mul(*([x] * (n % 5)))


def inv(x):
    return power(x, -1)


def bracket(x, y):
    return mul(inv(x), inv(y), x, y)


def delta(b, c):
    a = mul(b, c)
    y = power(mul(a, power(b, 2), power(a, 2)), 2)
    return mul(a, inv(y)), y


def shift(pair, n):
    for _ in range(n):
        pair = delta(*pair)
    return pair


def vword(b, c):
    return mul(power(b, -3), power(mul(b, c), 3),
               power(shift((b, c), 3)[1], -3))


def jword(b, c):
    u = mul(b, inv(mul(b, c)), delta(b, c)[1])
    return mul(vword(b, c), vword(*shift((b, c), 3)), inv(u))


def check_layers():
    a, b = {"": 1, "a": 1}, {"": 1, "b": 1}
    c = mul(inv(b), a)
    z = bracket(a, b)
    p, q = bracket(a, z), bracket(b, z)
    r, s, t = bracket(a, p), bracket(a, q), bracket(b, q)
    assert s == bracket(b, p)
    for weight, basis in enumerate(([a, b], [z], [p, q], [r, s, t]), 1):
        for exps in product(range(5), repeat=len(basis)):
            if any(exps):
                x = mul(*(power(g, i) for g, i in zip(basis, exps)))
                assert min(len(w) for w in x if w) == weight
    # Conjugation on the left by D and by E^{-1}, respectively.
    db = delta(b, c)[0]
    einv_a = mul(b, delta(c, inv(a))[0])
    h = mul(db, inv(b))
    j_inv = mul(einv_a, inv(a))
    for x in (mul(h, power(p, 2), q), mul(j_inv, p, power(q, 2))):
        assert all(not w or len(w) == 4 for w in x)
    assert jword(inv(a), b) == power(s, -2)
    print("Cubic rows (-2,-1), (1,2) and fourth layer 2s checked")


def score(a, b):
    return 1000*b - 695*a + 20


def check_bounds():
    r, e = Q(131, 200), Q(1, 50)
    assert 8*r - 3 > 0 and (8*r - 3)**2 > 5
    assert 1000*(r + 2*e) == 695
    assert 20 + 1000*(25*r*e**2 - 2*r*e - e**2) == -Q(1, 20)
    assert score(1, 1) == 325
    # V chooses i and optionally j. U adds a uniform multiple of i to k.
    for width in (1, 5):
        row = {(0, 0, 0): Q(1)}
        results = []
        for step in range(5):
            out = {}
            for (i, j, k), mass in row.items():
                if step % 2:
                    dest = [(i, j, (k + c*i) % 5) for c in range(5)]
                else:
                    dest = [(u, v, k) for u in range(5) for v in range(width)]
                for point in dest:
                    out[point] = out.get(point, 0) + mass/len(dest)
            row = out
            assert sum(row.values()) == 1
            if step % 2 == 0:
                results.append(row[0, 0, 0])
        base, second, third = results
        assert base == Q(1, 5*width)
        assert (second/base, third/base) == (Q(9, 25), Q(29, 125))
        assert score(second/base, third/base) == Q(9, 5)
    print("Normalized score at most -1/20 or exactly 9/5 or 325")


if __name__ == "__main__":
    check_layers()
    check_bounds()
