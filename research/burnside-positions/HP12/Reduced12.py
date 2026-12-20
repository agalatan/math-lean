#!/usr/bin/env python3
"""codex-2f29. Exact free reduction of the two ordered Hall–Petresco coefficients.
An integer names a word, a negative sign its inverse. Node 0 denotes the empty
word. Distinct parse trees can represent equal words. Subtree equality is used
only as a sufficient condition for skipping a common prefix.
"""
from functools import lru_cache, reduce
from math import comb
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")

X, Y = 1, 2
size = [0, 1, 1]
first = {1: 1, -1: -1, 2: 2, -2: -2}
children = {}
lookup = {}


def length(a):
    return size[abs(a)]


def pair(a, b):
    """Join already reduced words at a checked reduced seam."""
    if a == 0:
        return b
    if b == 0:
        return a
    assert first[-a] != first[b]
    if (a, b) not in lookup:
        i = len(size)
        size.append(length(a) + length(b))
        children[i], children[-i] = (a, b), (-b, -a)
        lookup[a, b], lookup[-b, -a] = i, -i
        first[i], first[-i] = first[a], first[-b]
    return lookup[a, b]


def split(stack):
    a, b = children[stack.pop()]
    stack.extend((b, a))


@lru_cache(maxsize=None)
def mul(a, b):
    """Maximal cancellation at the common prefix of a^-1 and b."""
    if not a or not b:
        return a or b
    s, t = [-a], [b]
    while s and t:
        u, v = s[-1], t[-1]
        if u == v:
            s.pop()
            t.pop()
        elif first[u] != first[v]:
            break
        elif length(u) >= length(v):
            split(s)
        else:
            split(t)
    return pair(-reduce(pair, reversed(s), 0), reduce(pair, reversed(t), 0))


def product(*ws):
    return reduce(mul, ws, 0)


@lru_cache(maxsize=None)
def power(a, n):
    if n == 0:
        return 0
    if n == 1:
        return a
    if n % 2:
        return mul(a, power(a, n - 1))
    w = power(a, n // 2)
    return mul(w, w)


def cj(a, b):
    return product(-b, a, b)


def cm(a, b):
    return mul(-a, cj(a, b))


def letters(a, limit):
    t = [a] if a else []
    w = []
    while t and len(w) < limit:
        if length(t[-1]) == 1:
            w.append(" xyYX"[t.pop()])
        else:
            split(t)
    return "".join(w)


def coefficients(x, y):
    defects, c = [0, 0], [0, 0]
    row, tri = 0, 0
    for n in range(2, 13):
        row = mul(row, cj(cm(x, y), power(y, n - 1)))
        tri = mul(cj(tri, mul(x, y)), row)
        d = product(-power(mul(x, y), n), power(x, n), power(y, n))
        assert product(-tri, d) == 0
        defects.append(d)
        tail = product(*(power(c[i], comb(n, i)) for i in range(2, n)))
        c.append(mul(-tail, d))
        assert mul(-mul(tail, c[n]), d) == 0
    return defects, c


def cyclic_length(a):
    return length(mul(a, a)) - length(a)


def straight_line(w):
    # Reindex just the nodes reachable from w in forward order.
    seen = {1, 2}
    def add(a):
        if abs(a) not in seen:
            seen.add(abs(a))
            for child in children[abs(a)]:
                add(child)
    add(w)
    index = {x: j+1 for j, x in enumerate(sorted(seen))}
    def ref(a):
        return index[abs(a)] if a > 0 else -index[-a]
    out = ["# codex-2f29", "# 1=x, 2=y, negative index=inverse. Swap both names for the other word.",
           "# root " + str(ref(w)), "# id\tleft\tright\tlength"]
    for i in sorted(seen - {1, 2}):
        a,b = children[i]
        assert abs(a)<i and abs(b)<i
        out.append(f"{index[i]}\t{ref(a)}\t{ref(b)}\t{length(i)}")
    return "\n".join(out) + "\n"


def main():
    d, c = coefficients(X, Y)
    e, s = coefficients(Y, X)
    cost = [0, 0]
    raw = [0, 0]
    print("n  conjugates  raw_letters  reduced  cyclic")
    for n in range(2, 13):
        for v, base in ((cost, comb(n, 2)), (raw, 4 * n)):
            v.append(base + sum(comb(n, i) * v[i] for i in range(2, n)))
        rhs = cj(mul(d[n], cm(power(Y, n), power(X, n - 1))), X)
        assert mul(-rhs, e[n]) == 0
        assert length(s[n]) == length(c[n])
        assert cyclic_length(s[n]) == cyclic_length(c[n])
        if n <= 5:
            print("  c" + str(n) + " begins " + letters(c[n], 32))
        print(n, cost[n], raw[n], length(c[n]), cyclic_length(c[n]))
    assert cost[12] == 13496678316 and raw[12] == 77886363504
    for sign in (1, -1):
        a = mul(c[12], sign * s[12])
        print("c12 times swap^" + str(sign), length(a), cyclic_length(a))
    print("c12 prefix", letters(c[12], 70))
    print("swap prefix", letters(s[12], 70))
    assert length(c[12]) == 11507828712
    assert cyclic_length(c[12]) == 11507828690
    grammar = straight_line(c[12])
    name = Path(__file__).with_suffix(".tsv")
    if sys.argv[1:] == ["--write"]:
        name.write_text(grammar)
    else:
        assert name.read_text() == grammar
    print("Reduced grammar has", len(grammar.splitlines()) - 4, "binary concatenations")


if __name__ == "__main__":
    main()
