#!/usr/bin/env python3
"""Read-only checks by codex-8e3d. Python standard library only.

Check two short decompositions with residual words for the 50-letter target.
For the 100-letter target, verify the prescribed signed multiplicities and
the single-Y coefficient with a nonzero next error for each "thin" list.
This does not compare the full truncated Magnus series or prove equality
through the claimed degree. No archive program is run.
"""
import argparse
import functools
import json
import math
from collections import Counter
from pathlib import Path

from width_inputs import HERE, PRODUCT, literals, read_data, require


def inv(s):
    return s[::-1].swapcase()


def reduce_word(s):
    stack = []
    for t in s:
        if stack and stack[-1] == t.swapcase():
            stack.pop()
        else:
            stack.append(t)
    return "".join(stack)


def fifty():
    d = json.loads((HERE / "residuals.json").read_bytes())
    z = json.loads(PRODUCT.read_bytes())["Z"]
    if d["target"] != z:
        raise ValueError("Target mismatch")
    for name in ("commutator", "cyclicCover"):
        item = d[name]
        if name == "commutator":
            a, b = item["A"], item["B"]
            r = inv(a)+inv(b)+a+b
        else:
            r = item["remainder"]
        p = "".join(x*5 for x in item["roots"])
        require(not set(p+r) - set("xyXY"), "Invalid free word")
        if not reduce_word(r) or reduce_word(p+r) != z:
            raise ValueError("Free reduction failed")
        print(name, "fifth powers", len(item["roots"]), "reduced residual length", len(reduce_word(r)))


# Store x displacement and signed y counts at each x level. With q=1+X,
# a y letter at x level a contributes q^a Y to coefficients of the form X^j Y.
@functools.lru_cache(maxsize=None)
def coeff(s):
    a = 0
    out = Counter()
    for t in s:
        if t in "xX":
            a += 1 if t == "x" else -1
        else:
            out[a] += 1 if t == "y" else -1
    return a, out


@functools.lru_cache(maxsize=None)
def bracket(s):
    if not s or set(s) - {"x", "y"}:
        raise ValueError("Unexpected bracket")
    if len(s) == 1:
        return coeff(s)
    if s.count("y") != 1 or s[:2] not in ("xy", "yx"):
        return 0, {}
    # [x,y] contributes 1-q^-1. Each further bracket on the right with x
    # multiplies by q^-1 - 1. A second y would kill this projection.
    r = len(s)-1
    sign = 1 if s[0] == "x" else -1
    return 0, {-i: sign*(-1)**(r+1+i)*math.comb(r, i) for i in range(r+1)}


def add(d, other, shift, scale):
    for i, v in other.items():
        d[i+shift] = d.get(i+shift, 0) + v*scale


def binom(n, j):
    return math.comb(n, j) if n >= 0 else (-1)**j*math.comb(j-n-1, j)


def thin(directory):
    roots, target = literals()
    # Burnside-Layers.tex, section "An explicit class-eighteen product".
    counts = [1,3,2,-2,2,3,1,1,2,-1,-2,1,-2,-2,1,-2,0,0,-2,0,0,0,0,0,0,0,0,0,0,-2,0]
    for n in range(10, 19):
        name = f"thin{n}.json"
        rows = json.loads(read_data(directory, name))
        c = Counter(w for w, _ in rows)
        if not all(w in roots or inv(w) in roots for w in c):
            raise ValueError("Unknown root")
        if [c[w]-c[inv(w)] for w in roots] != counts:
            raise ValueError("Wrong signed counts")
        p = Counter()
        ix = 0
        for w, h in rows:
            a, r = coeff(w*5)
            shift, d = 0, {}
            for key, ns in h:
                j, u = bracket(key)
                shift += j*int(ns)
                if not j and u:
                    add(d, u, shift, int(ns))
            # Product h w^5 h^-1 at position ix.
            add(p, d, ix, 1)
            add(p, r, ix+shift, 1)
            add(p, d, ix+a, -1)
            ix += a
        if ix != coeff(target)[0]:
            raise ValueError("X exponent mismatch")
        add(p, coeff(target)[1], 0, -1)
        p = {i: -v for i, v in p.items() if v}
        diffs = [sum(binom(i, j)*v for i, v in p.items()) for j in range(n+1)]
        if any(diffs[:-1]) or not diffs[-1]:
            raise ValueError("Unexpected signed discrepancy")
        print(name, len(rows), f"factors, target minus product at X^{n}Y", diffs[-1])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inputs", type=Path, help="Also test the nine thin lists from this directory")
    args = parser.parse_args()
    fifty()
    if args.inputs:
        thin(args.inputs)
