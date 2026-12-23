# research/burnside-factors/PartnerFour.py
# codex-2127, #699. Exact tests for PartnerFour.md.
from contextlib import redirect_stdout
from functools import lru_cache
from io import StringIO
from itertools import product
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("run with assertions enabled")

with redirect_stdout(StringIO()):
    prior = run_path(str(Path(__file__).with_name("PartnerLines.py")))
s = prior["s"]
assert len(s["P"]) == 80 and max(s["A"].values()) == 18
assert max(c for (p, q), c in s["A"].items() if len(p) == len(q) == 2) == 12
assert (1, 1, 4, 4) not in s["P"]


# Each turn stores (line, digit), with 0 for the unique Q line.
def shift(p, k):
    k %= len(p)
    return p[k:] + p[:k]


@lru_cache(None)
def rev(p):
    return tuple((p[-i][0], 5-p[-i][1]) for i in range(len(p)))


def depth(p, q):
    for i in range(1, 5):
        if p[i % len(p)] != q[i % len(q)]:
            return i
    raise AssertionError("alignment")


@lru_cache(None)
def digits(p):
    return tuple(d for line, d in p)


@lru_cache(None)
def short(line, at_p):
    return [tuple((line if (i % 2 == 0) == at_p else 0, d)
                  for i, d in enumerate(w)) for w in s["P"]]


def variants(at_p):
    for a, b, i, j in product(range(1, 5), repeat=4):
        if j in (i, 5-i):
            continue
        if at_p:
            yield ((1, a), (0, i), (2, b), (0, j))
        else:
            yield ((0, i), (1, a), (0, j), (2, b))


@lru_cache(None)
def charge(p, q):
    h = depth(p, q)
    at_p = bool(p[0][0])
    if len(q) == 2:
        assert h <= 3
        if not at_p:
            return 3+3*h
        if h == 2:
            square = q[0][0], 2*q[0][1] % 5
            if p[0] == square:
                return 3
            if p[2] == square:
                return 15
        return 6*h-3
    if not at_p:
        assert h <= 3
        return 6 if h >= 2 else (3 if p[1][0] == q[1][0] else 0)
    if h >= 3:
        return 12
    return 3 if h == 1 and p[0][0] == q[0][0] else 6


@lru_cache(None)
def short_end_twice(q, r, same):
    if same:
        return 2*s["A"][digits(q), digits(rev(r))]
    return depth(q, rev(r))*(12//len(q) + 12//len(r))


def contacts(variants=variants, charge=charge):
    arcs = vertices = 0
    for at_p in [False, True]:
        for p in variants(at_p):
            for line in [1, 2, 3]:
                for q in short(line, at_p):
                    for n in range(1, depth(p, q)+1):
                        z = charge(rev(shift(p, n)), rev(shift(q, n)))
                        assert charge(p, q) + z >= n*(3+12//len(q))
                        arcs += 1
            # The first short line not on U is named 3, the next new one 4.
            for l, m in product(range(1, 4), range(1, 5)):
                if m == 4 and l != 3:
                    continue
                if at_p and len({l, m, 1}) == 2:
                    continue
                for q in short(l, at_p):
                    c = charge(p, rev(q))
                    for r in short(m, at_p):
                        if (not at_p or l == m) and (p[0][1]+q[0][1]+r[0][1]) % 5:
                            continue
                        if q == rev(r):  # complete S alignment
                            continue
                        d = charge(rev(p), r)
                        assert 2*(c+d) + short_end_twice(q, r, l == m) <= 60
                        vertices += 1
    print("S147 replay, mixed arcs, U-S-S junctions", arcs, vertices)


def transfers():
    # Bound sender excess using only the two incompatibilities proved in §3.
    sends = set()
    for n, a, b in product(range(1, 5), (3, 9, 15), (3, 9, 15)):
        if a < b or (b >= 9 and n > 3) or (b == 15 and n > 2):
            continue
        extra = 3*n+a+b-30
        if extra > 0:
            sends.add((n, a, b, extra))
            assert 3*n+extra <= 12
    assert sends == {(1, 15, 15, 3), (2, 15, 15, 6), (3, 15, 9, 3)}
    assert all((i+j) % 5 for i, j in product((1, 2), repeat=2))
    # Receiving cases at lengths 1, 2, 3. UUU with a unit arm.
    assert max(6+12+12, 12+9+9, 12+12+6) == 30
    print("transfers by length and sender costs", sorted(sends))


def labels():
    free, inv = prior["free"], prior["inv"]

    def power(w, k):
        return w*k if k > 0 else inv(w)*(-k)

    j2 = "aabABABaBBabAbABababABBABaBabAABabbabAbbAB".translate(
        str.maketrans("abAB", "xyXY"))
    assert len(j2) == 42
    inputs = ["x"*a+"y"*b for a, b in product(range(5), repeat=2)] + [j2]
    choices = list(product((1, -1), (2, -2)))
    assert {(i+j) % 5 for i, j in choices} == {1, 2, 3, 4}
    count = 0
    for b in inputs:
        x0, y0 = (b.count(t)-b.count(inv(t)) for t in "xy")
        valid = 0
        for i, j in choices:
            t = (y0-i-j-x0) % 5
            r = (x0-t) % 5
            if not r*t:
                continue
            valid += 1
            for z in ("", "xyXY", "xyXY"*2):
                u = z+"xy"*r
                v = power("y", -i)+inv(u)+b+power("y", -j)
                assert (v.count("x")-v.count("X")-t) % 5 == 0
                assert (v.count("y")-v.count("Y")-2*t) % 5 == 0
                assert free(u+power("y", i)+v+power("y", j)+inv(b)) == ""
                # Write the actual lift times b^-1 as a product of fifth powers.
                w = prefix = ""
                roots = []
                for word, lift in [(u, True), (power("y", i), False),
                                   (v, True), (power("y", j), False)]:
                    for letter in word:
                        if lift:
                            pad = {"x": "xxyyXXYY", "y": "XXYYxxyy"}[letter.lower()]
                            if letter.isupper():
                                pad = inv(pad)
                            roots.extend([prefix+pad+inv(prefix),
                                          prefix+letter+pad+inv(prefix+letter)])
                            w += pad*5+letter+pad*5
                        else:
                            w += letter
                        prefix += letter
                assert free(w+inv(b)) == free("".join(h*5 for h in roots))
                count += 1
        assert valid >= 2
    # q y q^-1 y^-1 = (q y^-1) y (q y^-1)^-1 y^-1.
    pad = "XXYYxxyy"
    q = pad*5 + "y" + pad*5
    left = [pad, "y"+pad+"Y"]
    roots = left + ["y"+inv(w)+"Y" for w in reversed(left)]
    assert free(q+"y"+inv(q)+"Y") == free("".join(w*5 for w in roots))
    print("free certificates before finite correction, including J2", count)


contacts()
transfers()
labels()
