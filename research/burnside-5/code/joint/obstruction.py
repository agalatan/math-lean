"""codex-8e3d, #78. An exponent-five triple separating the three-factor test.

Run python3 -B code/joint/obstruction.py in research/burnside-5.
No packages, table or external inputs. The row numbers, spellings and
transport agree with lifts.mjs. The two relators and substitutions are
from research/burnside-joint/manuscript/TripleSeven.tex, pp. 12–13.

Use the nonunital tensor algebra I on a,b,c over F_5 truncated after
degree five. Map each group letter t to 1+t. In 1+I the subgroup 1+I^4
is additive. Its conjugation action adds the bracket of the degree-four
part with the linear part of the conjugator. For z in I the fifth power
of 1+z is one plus the fifth tensor power of its linear part.

Build the subspace V of I^4 spanned by those powers and the relators
minus one, closing under brackets and the substitutions below. Thus
(1+I)/(1+V) is a group of exponent dividing five. In its marked triple
both relation orbits vanish. Every weight-four difference centralizes
P of weight two by truncation. Yet the transported factorization fails.
This model need not come from three consecutive translates in B(2,5).
"""
from itertools import product

if not __debug__:
    raise SystemExit("Enable assertions for the replay.")

LETTERS = "abc"
ROWS = {
    45: ("aCbccAABBcBaBBCABaC", "AAbcaCaBABCBaBccBBC"),
    161: ("AccbCaCaBACBBaBcBBA", "BccBaBCBABaCacbAACB"),
    187: ("BaCaCbccAABBcBaBBCA", "BBcBaBBCABaCaCbccAA"),
}
RHO = "bDDCdAccddBADABadbaCDcACbaBa"
NORM = "ABcbbAbbcBAcbABBcBBAbc"


def inv(w):
    return w[::-1].swapcase()


def by(w, h):
    return inv(h) + w + h


def comm(w, h):
    return inv(w) + by(w, h)


def substitute(w, images):
    return "".join(images[t] if t.islower() else inv(images[t.lower()]) for t in w)


def plus(x, y, scale=1):
    out = x.copy()
    for t, n in y.items():
        v = (out.get(t, 0) + scale * n) % 5
        if v:
            out[t] = v
        else:
            out.pop(t, None)
    return out


TENSORS = ["".join(w) for i in range(6) for w in product(LETTERS, repeat=i)]


def expand(w):
    """Magnus expansion minus one. For an inverse solve new*(1+t)=old."""
    v = {"": 1}
    for letter in w:
        t = letter.lower()
        assert t in LETTERS
        positive = letter.islower()
        # The first 121 tensors comprise degrees zero through four.
        for u in (reversed(TENSORS[:121]) if positive else TENSORS[:121]):
            if v.get(u):
                v[u+t] = (v.get(u+t, 0) + (1 if positive else -1) * v[u]) % 5
    del v[""]
    return {t: n for t, n in v.items() if n}


def tensor_map(images):
    """Images of degree 4 and 5 monomials. Only linear and quadratic parts matter."""
    letters = {t: {w: v for w, v in expand(u).items() if len(w) <= 2}
               for t, u in zip(LETTERS, images)}
    out = {}
    for w in TENSORS[40:]:
        row = {"": 1}
        for t in w:
            new = {}
            for u, i in row.items():
                for v, j in letters[t].items():
                    if len(u+v) <= 5:
                        new[u+v] = (new.get(u+v, 0) + i*j) % 5
            row = new
        out[w] = row
    return out


# Phi_z sends (a,b,c) to (a^(z(a,b)^-1), b, c^z(b,c)).
# Modulo degree three its linear part is the identity. Its quadratic
# corrections depend linearly on the two exponent sums of z. On I^4
# at most one such correction survives a substitution. Thus invariance
# under Phi_a and Phi_b implies invariance under all Phi_z.
MOVES = [tensor_map(images) for images in [
    ("c", "b", "a"), ("aa", "bb", "cc"),
    ("a", "b", "Bcb"), ("baB", "b", "c"),
]]


def consequences(row):
    for move in MOVES:
        changed = {}
        for u, i in row.items():
            changed = plus(changed, move[u], i)
        yield changed
    for t in LETTERS:
        left = {u+t: i for u, i in row.items() if len(u) == 4}
        right = {t+u: i for u, i in row.items() if len(u) == 4}
        yield plus(left, right, -1)


def reduce_row(row, basis):
    while row:
        pivot = min(row, key=lambda u: (len(u), u))
        if pivot not in basis:
            break
        row = plus(row, basis[pivot], -row[pivot])
    return row


def close(basis, inputs):
    inputs = list(inputs)
    todo = inputs.copy()
    while todo:
        row = reduce_row(todo.pop(), basis)
        if not row:
            continue
        pivot = min(row, key=lambda u: (len(u), u))
        assert len(pivot) >= 4
        row = plus({}, row, pow(row[pivot], 3, 5))
        basis[pivot] = row
        todo.extend(consequences(row))
    assert all(not reduce_row(u, basis) for u in inputs)
    assert all(not reduce_row(u, basis)
               for r in basis.values() for u in consequences(r))


def obstruction(row):
    # This functional separates the error from V. Its own kernel is
    # not used for the normal subgroup.
    weights = {"aacbb": 1, "aacab": 1, "aabcb": 4, "aabab": 2,
               "aaacb": 3, "aaabc": 1, "aaabb": 3, "aabb": 4}
    return sum(k * row.get(t, 0) for t, k in weights.items()) % 5


def main():
    rho = substitute(RHO, dict(a="a", b="b", c=by("a", "c"), d=by("b", "c")))
    basis = {}
    close(basis, (expand(("a"*i + "b"*j + "c"*k)*5)
                  for i, j, k in product(range(5), repeat=3)))
    assert len(basis) == 21
    close(basis, [expand(rho)])
    assert len(basis) == 33
    close(basis, [expand(NORM)])
    assert len(basis) == 34
    assert all(obstruction(u) == 0 for u in basis.values())
    print("Relation dimensions after powers, mixed orbit, norm orbit: 21, 33, 34.")

    d = "abAB"
    q = by(d, "A")
    k = inv(q) + by("c", "b")
    p = by(d, k)
    g = comm(comm(by("a", k), p), p)
    assert min(map(len, expand(p))) == 2

    def transport(w, j):
        images = dict(a="a", b="b", c=by("c", "b"*j))
        kj = substitute(k, images)
        return by(substitute(w, images), inv(kj) + k)

    factors = []
    for j, i in enumerate((45, 161, 187)):
        u, v = ROWS[i]
        diff = u + inv(v)
        assert all(len(t) >= 4 for t in expand(diff))
        shifted = transport(diff, j)
        assert not expand(comm(p, diff))
        assert not expand(comm(p, shifted))
        factors.append(shifted)
    x, y, z = factors
    error = expand(x + y + inv(z) + inv(g))
    assert min(map(len, error)) == 5
    assert reduce_row(error, basis)
    assert obstruction(error) == 2
    print("All three centralizations hold. Degree-five factorization error evaluates to 2.")


if __name__ == "__main__":
    main()
