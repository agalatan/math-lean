"""codex-2f29. Exact centered-product cyclic module over F_5.
Run with Python 3.10+ and assertions enabled. No imports from the repository.
"""
from functools import reduce
from itertools import product

if not __debug__:
    raise RuntimeError("Enable assertions")

# Polynomials in x=q-1, y=a-1. Only x^4=y^4=0 are discarded in mul.
one = {"": 1}
q = {"": 1, "x": 1}
a = {"": 1, "y": 1}


def add(f, g, k=1):
    out = f.copy()
    for w, c in g.items():
        out[w] = (out.get(w, 0) + k*c) % 5
        if not out[w]:
            del out[w]
    return out


def mul(f, g):
    out = {}
    for u, i in f.items():
        for v, j in g.items():
            w = u+v
            if "xxxx" not in w and "yyyy" not in w:
                out[w] = (out.get(w, 0) + i*j) % 5
    return {w: c for w, c in out.items() if c}


def power(g, i):
    return reduce(mul, [g]*(i % 5), one)


def norm(u, v):
    g = mul(u, v)
    h = mul(power(v, -1), power(u, -1))
    return reduce(add, [one, g, h, mul(g, g), mul(h, h)])


def runs(w):
    # No blocks longer than three remain.
    return len(w)-w.count("xx")-w.count("yy")-w.count("xxx")-w.count("yyy")


def lead(f):
    return max(f, key=lambda w: (runs(w), len(w), w))


def words(n):
    for k in range(n+1):
        for exps in product([1, 2, 3], repeat=k):
            yield "".join("yx"[j % 2]*r for j, r in enumerate(exps))


def spanning():
    # A row f means z*f=0. Multiplication on the right is valid.
    # The pivot order is by decreasing run count, length, then lexicographic.
    piv = {}

    def eliminate(f):
        f = {w: t for w, t in f.items() if not w.startswith("x")}
        while f and (w := lead(f)) in piv:
            f = add(f, piv[w], -f[w])
        return f

    def insert(f):
        f = eliminate(f)
        if f:
            w = lead(f)
            f = {v: t*pow(f[w], -1, 5) % 5 for v, t in f.items()}
            piv[w] = f
            if runs(w) < limit:
                for t in "xy":
                    insert(mul(f, {t: 1}))

    norms = [norm(power(u, i), power(v, j)) for i, j in product(range(1, 5), repeat=2)
             for u, v in [(q, a), (a, q)]]
    for limit in range(4, 7):
        if limit == 4:
            # z q^{a^-1} = z (q^a)^-1
            r = mul(mul(a, q), power(a, -1))
            s = mul(mul(power(a, -1), power(q, -1)), a)
            insert(add(r, s, -1))
        for w, row in list(piv.items()):
            if runs(w) == limit-1:
                for t in "xy":
                    insert(mul(row, {t: 1}))
        for r in norms:
            for w in words(limit-3):
                if w not in piv:
                    f = mul({w: 1}, r)
                    if f and runs(lead(f)) <= limit:
                        insert(f)
        free = [s for s in words(limit) if s not in piv]
        print("Nonpivots by run count", [sum(runs(s) == i for s in free) for i in range(limit+1)])
    span = [s for s in free if runs(s) <= 3]
    assert len(span) == 17 and all(runs(s) in (0, 1, 2, 3, 6) for s in free)

    def coordinates(f):
        out = {}
        while f:
            f = eliminate(f)
            if f:
                w = lead(f)
                assert w in span
                out[w] = f.pop(w)
        return tuple(out.get(w, 0) for w in span)

    # No assertion that these names are independent.
    return [[[i for i in coordinates(mul({s: 1}, g))] for s in span] for g in (q, a)]


# Finite matrix operations modulo five.
def eye(n):
    return [tuple(int(i == j) for j in range(n)) for i in range(n)]


def mm(m, n):
    cols = list(zip(*n, strict=True))
    return [tuple(sum(x*y for x, y in zip(row, col, strict=True)) % 5 for col in cols) for row in m]


def minus(m, n):
    return [tuple((x-y) % 5 for x, y in zip(r, s, strict=True)) for r, s in zip(m, n, strict=True)]


def fourth(g):
    g2 = mm(g, g)
    return mm(g2, g2)


def comm(x, y):
    return reduce(mm, [fourth(x), fourth(y), x, y])


def echelon(gens):
    piv = {}
    for v in gens:
        for i in range(len(v)):
            k = v[i]
            if k:
                if i not in piv:
                    piv[i] = tuple(t*pow(k, -1, 5) % 5 for t in v)
                    break
                v = tuple((a-k*b) % 5 for a, b in zip(v, piv[i], strict=True))
    return list(piv.values())


def operators():
    Q, A = spanning()
    I = eye(17)
    extra = echelon(fourth(minus(reduce(mm, [Q, Q, A, Q, A, A]), I)))
    assert len(extra) == 2
    print("Two extra relations", extra)
    # Choose the following 15 word representatives, alongside both relations.
    basis = ["", "y", "yx", "yy", "yxy", "yyx", "yyy", "yyxy", "yyyx",
             "yyxyx", "yyxyy", "yyyxx", "yyyxy", "yyyxyx", "yyyxyy"]
    letters = {"x": minus(Q, I), "y": minus(A, I)}
    names = [reduce(mm, [letters[t] for t in s], I)[0] for s in basis]
    B = names + extra
    # Invert the matrix of representatives and relations.
    rows = echelon([r+s for r, s in zip(B, I, strict=True)])
    assert len(rows) == 17
    rows.sort(key=lambda r: next(j for j, k in enumerate(r) if k))
    for i in reversed(range(17)):
        assert rows[i][i] == 1
        for j in range(17):
            if j != i:
                rows[j] = tuple((a-rows[j][i]*b) % 5 for a, b in zip(rows[j], rows[i], strict=True))
    inv = [r[17:] for r in rows]
    assert mm(B, inv) == I

    def change(T):
        return [r[:15] for r in mm(mm(names, T), inv)]

    return change(Q), change(A), [len(w) for w in basis]


def verify():
    Q, A, weights = operators()
    I = eye(15)
    X, Y = minus(Q, I), minus(A, I)
    for T in (X, Y):
        assert all(not c or weights[i] < weights[j] for i, r in enumerate(T) for j, c in enumerate(r))
    for n in range(7):
        for word in product((Q, A), repeat=n):
            assert not any(map(any, fourth(minus(reduce(mm, word, I), I))))
    print("All 127 short words satisfy the fourth-power identity")
    z = [I[0]]
    assert len(echelon([reduce(mm, w, z)[0] for n in range(7) for w in product((X, Y), repeat=n)])) == 15
    conjugates = [Q]
    for _ in range(4):
        conjugates.append(reduce(mm, [fourth(A), conjugates[-1], A]))
    assert mm(z, Q) == reduce(mm, [z, conjugates[4], conjugates[1]]) == z
    d = reduce(mm, [z, Y, Y, Y, X, Y])
    top = tuple((x+y) % 5 for x, y in zip(mm(d, X)[0], mm(d, Y)[0], strict=True))
    assert top == (0,)*13+(1, 1)
    assert mm(z, minus(comm(comm(Q, conjugates[1]), Q), I)) == [top]
    for P, R, S in product(conjugates, repeat=3):
        triple = comm(comm(P, R), S)
        for row in minus(triple, I):
            assert not any(row[:13]) and row[13] == row[14]
        for T in conjugates:
            assert mm(triple, T) == mm(T, triple)
    print("gamma_4(N) acts trivially, gamma_3(N) displacement line", top)

    def leading(T):
        return [tuple(t if weights[j] == weights[i]+1 else 0 for j, t in enumerate(r))
                for i, r in enumerate(T)]

    L = [leading(X), leading(Y)]
    for i in range(5):
        vectors = [(0,)*13 + (i, (1-i) % 5)]
        dims = []
        for _ in range(7):
            dims.append(len(vectors))
            vectors = echelon(
                [tuple(r[0] for r in mm(T, [[c] for c in v])) for v in vectors for T in L])
        assert dims == [1, 2, 2, 3, 2, 1, 1]
    print("All five normalized top covectors yield dimensions", dims, "total", sum(dims))


if __name__ == "__main__":
    verify()
