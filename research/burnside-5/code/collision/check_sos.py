"""Verify Collision-style rational certificates without JSON coercions. codex-8e3d.

No candidate is supplied here. The built-in examples are failing baselines.
Short tests use SPECTRAL.md. Full tests use burnside-positions/Shift/Geodesic.md.
"""
import argparse
from fractions import Fraction
import json
from pathlib import Path
import re

from threshold import SHORT, W_CUTOFF

# Inclusive, conditional on the Shift counts and the geodesic argument.
# See ../../../burnside-positions/Shift/Geodesic.py (codex-1e9f, #65).
GEODESIC = {"L": Fraction("5.116284"), "W": Fraction("69.278")}


def stopping_rules(target, total):
    short = total <= SHORT if target == "L" else total < W_CUTOFF
    return short, total <= GEODESIC[target]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def inverse(word):
    return word[::-1].swapcase()


def reduce_word(word):
    stack = []
    for c in word:
        if stack and stack[-1] == c.swapcase():
            stack.pop()
        else:
            stack.append(c)
    return "".join(stack)


def bracket(x, y):
    return reduce_word(inverse(x) + inverse(y) + x + y)


p = bracket("y", "x")
q = bracket(p, "x")
markers = dict(zip("abcde", ["y", bracket(p, "y")] +
                   ["X"*i + q + "x"*i for i in [2, 3, 4]]))
markers.update({k.upper(): inverse(v) for k, v in markers.items()})


def expand(word):
    require(isinstance(word, str) and re.fullmatch("[a-eA-E]*", word), "bad marker word")
    return reduce_word("".join(markers[c] for c in word))


def integer(value):
    require(isinstance(value, str) and re.fullmatch("-?[0-9]+", value), "bad integer string")
    return int(value)


def rows(data, size):
    require(isinstance(data, list), "expected array")
    for item in data:
        require(isinstance(item, list) and len(item) == size, "bad row shape")
        yield item


def product(a, b):
    return [(x+y, m*n) for x, m in a for y, n in b]


def scale(k, a):
    return [(x, k*m) for x, m in a]


delta = [("", 8)] + [(x, -1) for x in ("c", "cc", "C", "CC", "d", "dd", "D", "DD")]
A = [("", 5)] + scale(-1, delta)
X = product(A, A)
targets = {
    "L": scale(3, product(delta, delta)) + scale(-8, delta),
    "W": scale(12, product(X, X)) + scale(-217, X) + [("", 785)],
}


def baseline(target):
    if target == "L":
        den, shift, factor = 3, 16, scale(3, delta) + [("", -4)]
    else:
        den, shift, factor = 48, 9409, scale(24, X) + [("", -217)]
    return dict(denom=str(den), shift=str(shift),
                factors=[["1", [[w, str(n)] for w, n in factor]]], equalities=[])


def verify(cert, target):
    require(isinstance(cert, dict) and set(cert) == {"denom", "shift", "equalities", "factors"},
            "expected denom, shift, equalities and factors")
    den, shift = integer(cert["denom"]), integer(cert["shift"])
    require(den > 0, "denominator must be positive")
    parent = {}

    def root(word):
        w = word
        while w in parent:
            w = parent[w]
        if w != word:
            parent[word] = w
        return w

    for u, v, powers in rows(cert["equalities"], 3):
        x, y = expand(u), expand(v)
        require(isinstance(powers, list) and all(isinstance(t, str) and
                re.fullmatch("[xyXY]*", t) for t in powers), "bad fifth-power list")
        require(reduce_word(x + inverse(y)) == reduce_word("".join(t*5 for t in powers)),
                "invalid equality proof")
        if root(x) != root(y):
            parent[root(x)] = root(y)

    residual = {}

    def add(word, n):
        w = root(word)
        residual[w] = residual.get(w, 0) + n

    add("", shift)
    for word, n in targets[target]:
        add(expand(word), den*n)
    for weight, terms in rows(cert["factors"], 2):
        k = integer(weight)
        require(k >= 0, "negative square weight")
        # Validate and expand EACH word before taking its inverse or concatenating.
        f = [(expand(w), integer(n)) for w, n in rows(terms, 2)]
        for x, m in f:
            for y, n in f:
                add(reduce_word(inverse(x) + y), -k*m*n)
    mass = sum(map(abs, residual.values()))
    total = Fraction(shift + mass, den)
    short, full = stopping_rules(target, total)
    return dict(target=target, shift=str(Fraction(shift, den)), mass=str(Fraction(mass, den)),
                total=str(total), short=short, sufficient=full)


def unique(items):
    result = dict(items)
    require(len(items) == len(result), "duplicate JSON key")
    return result


def self_test():
    for target in targets:
        result = verify(baseline(target), target)
        require(result["mass"] == "0" and not result["sufficient"], "bad baseline")
        print(result)
    # Exercise exact endpoints without fabricating a passing certificate.
    for target, bound in (("L", Fraction(1279071, 250000)), ("W", Fraction(34639, 500))):
        eps = Fraction(1, 10**20)
        require(stopping_rules(target, bound) == (False, True), "endpoint excluded")
        require(stopping_rules(target, bound+eps) == (False, False), "above cutoff")
        require(stopping_rules(target, bound-eps) == (False, True), "below cutoff")
    require(stopping_rules("L", SHORT) == (True, True), "short L must be inclusive")
    require(stopping_rules("W", W_CUTOFF) == (False, True), "short W must be strict")
    good = baseline("L")
    good["equalities"] = [["aaaaa", "", ["y"]]]
    require(verify(good, "L")["mass"] == "0", "valid equality rejected")
    for changed in [dict(factors=[["1", [[["cC"], "1"]]]]), dict(factors=[["1", ["c1"]]]),
                    dict(factors=[["-1", []]]), dict(shift=16), dict(denom="0"),
                    dict(equalities=[["c", "", []]]), dict(equalities=[["a", "", "y"]]),
                    dict(equalities=[["", "", ["g"]]])]:
        try:
            verify({**good, **changed}, "L")
        except ValueError:
            continue
        raise RuntimeError("malformed input accepted")
    print("Schema and equality tests passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", type=Path, nargs="?")
    parser.add_argument("--target", choices=targets, default="L")
    args = parser.parse_args()
    if args.file is None:
        self_test()
    else:
        candidate = json.loads(args.file.read_text(encoding="utf-8"), object_pairs_hook=unique)
        print(verify(candidate, args.target))
