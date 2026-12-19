"""codex-2f29, S65. Lower bound in a truncated tensor algebra over F_5.

Represent a polynomial by a dictionary of words of length at most four.
In positive degree the fifth power vanishes, so all elements of 1+I have
order dividing five. Each of the eight defects has only a degree-four
part after subtracting one. Each selected span is a two-sided ideal,
since multiplication by I kills degree four. Quotient by that span.
The leading parts of group elements in 1+I^j add modulo I^(j+1).
The ranks below therefore give lower bounds for the successive subgroup
factor dimensions, without assuming that the group is nilpotent in advance.
"""


def norm(p):
    return {i: c % 5 for i, c in p.items() if c % 5}


def mul(x, y):
    p = {}
    for i, c in x.items():
        for j, d in y.items():
            if len(i + j) <= 4:
                p[i + j] = p.get(i + j, 0) + c * d
    return norm(p)


def power(x, n):
    r = {"": 1}
    for _ in range(n % 5):
        r = mul(r, x)
    return r


def comm(x, y):
    return mul(mul(power(x, -1), power(y, -1)), mul(x, y))


def equation(u, v):
    u_v = mul(mul(power(v, -1), u), v)
    return comm(comm(u, power(u_v, 2)), mul(power(v, -2), u))


def part(e, n):
    assert e.get("") == 1 and all(len(w) >= n or w == "" for w in e)
    return {w: e[w] for w in e if len(w) == n}


def rank(rows):
    echelon = {}
    for p in rows:
        while p:
            lead = min(p)
            if lead not in echelon:
                echelon[lead] = p
                break
            q = echelon[lead]
            c = p[lead] * pow(q[lead], -1, 5)
            p = norm({w: p.get(w, 0) - c * q.get(w, 0) for w in p.keys() | q.keys()})
    return len(echelon)


x, y = {"": 1, "x": 1}, {"": 1, "y": 1}
z = comm(x, y)
a, b = comm(x, z), comm(y, z)
d4 = [comm(a, x), comm(a, y), comm(b, y)]
eqs = [part(equation(power(u, i), power(v, i)), 4)
       for u, v in [(x, y), (y, x)] for i in [1, 2, 3, 4]]
for name, selected, expected in [
        ("crossed", [eqs[0], eqs[7]], 2),
        ("same direction", [eqs[0], eqs[3]], 1),
        ("all eight", eqs, 2)]:
    assert rank(selected) == expected
    ranks = [rank([part(v, n) for v in rows])
             for n, rows in [(1, [x, y]), (2, [z]), (3, [a, b])]]
    ranks.append(rank(selected + [part(e, 4) for e in d4]) - rank(selected))
    assert ranks == [2, 1, 2, 3-expected]
    print(name, "equation rank", expected, "generated dimensions", ranks,
          "lower order", 5**sum(ranks))
