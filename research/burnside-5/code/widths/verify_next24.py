#!/usr/bin/env python3
"""Degree-fourteen obstruction for prescribed degree-five rows. codex-8e3d.

Recheck the mod-five linear obstruction in Burnside-TwentyFour with
the two small inputs next to this file and the tracked 24-root product.
Check the spanning step by independent ranks of additive coproducts.
See notes/WIDTHS.md for the mathematical argument.
"""
import functools
import itertools
import json
from collections import Counter

from width_inputs import HERE, PRODUCT, require


def words(n):
    return ("".join(word) for word in itertools.product("xy", repeat=n))


def lyndon(s):
    return all(s < s[i:] for i in range(1, len(s)))


def split(s):
    i = next(i for i in range(1, len(s)) if lyndon(s[i:]))
    return s[:i], s[i:]


@functools.lru_cache(maxsize=None)
def shuffle(u, v):
    """Row for the coefficient of u tensor v in the additive coproduct."""
    if not u or not v:
        return {u+v: 1}
    out = {}
    for w, c in shuffle(u[1:], v).items():
        out[u[0]+w] = c
    for w, c in shuffle(u, v[1:]).items():
        s = v[0]+w
        out[s] = (out.get(s, 0) + c) % 5
    return {s: c for s, c in out.items() if c}


def primitive_dimension(n):
    """Nullity of all nontrivial shuffle rows, computed over F_5."""
    pivots = {}
    for i in range(1, n//2 + 1):
        for u in words(i):
            for v in words(n-i):
                if i == n-i and v < u:
                    continue
                row = dict(shuffle(u, v))
                while row:
                    lead = max(row)
                    a = row[lead]
                    if lead not in pivots:
                        d = pow(a, -1, 5)
                        pivots[lead] = {s: c*d % 5 for s, c in row.items()}
                        break
                    for s, c in pivots[lead].items():
                        t = (row.get(s, 0) - a*c) % 5
                        if t:
                            row[s] = t
                        else:
                            row.pop(s, None)
    return 2**n - len(pivots)


def check_span(labels):
    """Check that the 213 group-word changes span every admissible multiplier."""
    # The least monomial of a Lyndon bracket is its label with coefficient 1:
    # at each bracket [U,V] the leading part is uv - vu for the two leading
    # polynomials, whose least monomials concatenate in increasing order.
    def triangular(s):
        if len(s) == 1:
            return True
        u, v = split(s)
        return u+v < v+u and triangular(u) and triangular(v)

    require(all(triangular(s) for s in labels), "Bad bracket order")
    # The extra [x,y]^5 has leading part (xy-yx)^5 and least word (xy)^5.
    leaders = set(labels) | {"xy"*5}
    require(len(leaders) == 213, "Unexpected number of leading terms")
    dims = [primitive_dimension(n) for n in range(6, 11)]
    require(dims == [sum(len(s) == n for s in leaders) for n in range(6, 11)],
            "Missing a primitive direction")
    print("Primitive dimensions over F_5 in degrees 6-10:", dims)


def check():
    known = json.loads(PRODUCT.read_bytes())
    require(len(known["Z"]) == 50 and len(known["roots"]) == 24, "Unexpected target")
    raw = (HERE / "witness.txt").read_text()
    w = {bin(int(i))[3:].translate(str.maketrans("01", "xy")): int(t)
         for i, t in (line.split() for line in raw.splitlines())}
    require(len(w) == 104 and all(10 <= len(s) <= 14 and s.count("y") <= 4
                                  and 0 < t < 5 for s, t in w.items()), "Bad functional")
    low = json.loads((HERE / "low.json").read_bytes())
    require(len(low) == 23, "Bad reference count")

    # Restrict the integral Magnus series mod five to a substring-closed set.
    # This preserves every convolution needed for the 104 selected coefficients.
    support = {s[i:j] for s in w for i in range(len(s)) for j in range(i, len(s)+1)}
    support.update(t for n in range(6) for t in words(n))
    cuts = {s: [(s[:i], s[i:]) for i in range(len(s)+1)] for s in support}
    one = {"": 1}

    def mul(a, b):
        if not a or not b:
            return {}
        if a == one:
            return b
        if b == one:
            return a
        d = {}
        if len(a)*len(b) < 3*len(support):
            for s, u in a.items():
                for t, v in b.items():
                    if s+t in support:
                        d[s+t] = (d.get(s+t, 0) + u*v) % 5
        else:
            d = {s: sum(a.get(x, 0)*b.get(y, 0) for x, y in splits) % 5
                 for s, splits in cuts.items()}
        return {s: u for s, u in d.items() if u}

    def prod(xs):
        return functools.reduce(mul, xs, one)

    def power(a, n):
        # For units (1+u)^25 = 1+u^25, hence 1 in our truncation.
        # For nonunits only the exponents 0 to 4 are used.
        n = int(n) % 25
        if not n:
            return one
        if n == 1:
            return a
        h = power(a, n//2)
        return prod([h, h] + [a]*(n % 2))

    @functools.lru_cache(maxsize=None)
    def bracket(s):
        if len(s) == 1:
            return {"": 1, s: 1}
        u, v = split(s)
        a, b = bracket(u), bracket(v)
        return prod([power(a, -1), power(b, -1), a, b])

    def augmentation(a):
        return {s: v for s, v in a.items() if s}

    def score(a):
        return sum(t*a.get(s, 0) for s, t in w.items()) % 5

    def literal(s):
        return prod(power(bracket(c.lower()), -1 if c.isupper() else 1) for c in s)

    def row(coeffs):
        return prod(power(bracket(s), k) for s, k in coeffs if len(s) <= 5)

    roots = [row(r) for r in known["roots"]]
    require(not any(roots[-1].get(c, 0) for c in "xy"), "Unexpected final abelianization")
    labels = [s for n in range(2, 6) for s in words(n) if lyndon(s)]
    require(len(labels) == 12, "Unexpected number of low labels")
    references = []
    for actual, (s, k, digits, _) in zip(roots, low):
        require(len(digits) == 14 and all(i in range(5) for i in digits), "Bad digits")
        ex = [i if i < 3 else i-5 for i in digits]
        coeffs = list(zip(labels, ex)) + [("x", 5*ex[12]), ("y", 5*ex[13])]
        reference = power(mul(literal(s), row(coeffs)), k)
        references.append(reference)
        require(all(actual.get(t, 0) == reference.get(t, 0) for t in support
                    if len(t) <= 5), "Root truncation mismatch")
    target = literal(known["Z"])
    initial = prod(power(r, 5) for r in references)
    require(all(target.get(t, 0) == initial.get(t, 0) for t in support if len(t) <= 5),
            "The 23 references do not give the degree-five target")
    residual = (score(target) - score(initial)) % 5
    require(residual == 3, "Wrong residual score")

    # For each root s form the functional on V after substituting
    # sum_j (s-1)^j s V (s-1)^(4-j). Evaluate on 213 candidate changes.
    high = [s for n in range(6, 11) for s in words(n) if lyndon(s)]
    check_span(high)
    changes = [augmentation(bracket(s)) for s in high]
    changes.append(augmentation(power(bracket("xy"), 5)))
    scores = Counter()
    require(len(changes) == 213, "Unexpected number of changes")
    for r in references:
        p = [power(augmentation(r), j) for j in range(5)]
        left = [mul(a, r) for a in p]
        response = Counter()
        for s, wt in w.items():
            for i in range(len(s)-5):
                for j in range(i+6, min(i+11, len(s)+1)):
                    response[s[i:j]] += wt*sum(left[k].get(s[:i], 0)*p[4-k].get(s[j:], 0)
                                                 for k in range(5))
        scores.update(sum(response[s]*u for s, u in a.items()) % 5 for a in changes)
    require(scores == {0: 4899}, "A high-degree change survived")

    # A fifth power with zero abelianization mod five may contribute a pure
    # X^5 block plus four mixed blocks to a selected word. At most one mixed
    # block can have length three. Check the four resulting symmetrizations.
    for t in ("", "xxy", "xyx", "yxx"):
        orders = set(itertools.permutations(("xxxxx", t or "*", "*", "*", "*")))
        total = sum(score(prod({"xy": 1, "yx": 4} if s == "*" else {s: 1} for s in order))
                    for order in orders)
        require(total % 5 == 0, "A zero-vector direction survived")
    print(f"next24 pass. {len(w)} terms, 23 matched low rows, residual {residual} mod 5, "
          f"{scores[0]:,} zero responses and 4 vanishing zero-vector sums.")


if __name__ == "__main__":
    check()
