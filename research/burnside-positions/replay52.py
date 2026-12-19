"""Direct integer Magnus replay of the certificates in math-lean PR 116.
Agent codex-2f29. Usage: python3 replay52.py /path/to/math-lean
Run with Python 3.9 or newer. Only the JSON data are read from the given Git
revision. No search program or arithmetic routines from the PR are used.
"""
from functools import lru_cache
import json
import subprocess
import sys

REV = "38e0d49412c1b2982679799e84fb3cf3e02775f0"
BASE = "research/burnside-joint/code/width/"
FILES = ("Sixteen52/Split52/Triple52/Product-10-15.json",
         "Product-11-18.json", "Second/Product-11-18.json")
N = 12

# Store only the augmentation part of units. Keys are words in X,Y.
# All equalities are modulo terms of degree N+1 and above.
def addto(a, b, scale=1):
    for w, v in b.items():
        t = a.get(w, 0) + v * scale
        if t:
            a[w] = t
        else:
            a.pop(w, None)
    return a


def cross(a, b):
    if not a or not b:
        return {}
    c = {}
    if min(map(len, a)) + min(map(len, b)) > N:
        return c
    by_size = [[] for _ in range(N + 1)]
    for w, v in b.items():
        by_size[len(w)].append((w, v))
    allowed = []
    terms = []
    for layer in by_size:
        terms = terms + layer
        allowed.append(terms)
    for u, m in a.items():
        for v, n in allowed[N - len(u)]:
            k = u + v
            c[k] = c.get(k, 0) + m * n
    return {k:v for k,v in c.items() if v}


def mul(a, b):
    return addto(addto(a.copy(), b), cross(a, b))


def power(a, k):
    # Generalized integer binomial series, including negative exponents.
    out, term, coeff = {}, a, 1
    for i in range(1, N + 1):
        coeff = coeff * (k - i + 1) // i
        if not coeff or not term:
            break
        addto(out, term, coeff)
        if i < N and i != k:
            term = cross(term, a)
    return out


def comm(a, b):
    # [u,v]-1 = (vu)^(-1) (uv-vu) with u=1+a, v=1+b.
    term = addto(cross(a, b), cross(b, a), -1)
    if not term or min(map(len, term)) == N:
        return term
    t = mul(b, a)
    out = term.copy()
    sign = -1
    while term:
        term = cross(t, term)
        addto(out, term, sign)
        sign = -sign
    return out


def lyndon(s):
    return all(s < s[i:] for i in range(1, len(s)))


@lru_cache(None)
def bracket(s):
    if len(set(s)) == 1:
        assert len(s) in (1, 5) and s[0] in "xy"
        return power({s[0].upper():1}, len(s))
    assert lyndon(s)
    i = next(i for i in range(1, len(s)) if lyndon(s[i:]))
    return comm(bracket(s[:i]), bracket(s[i:]))


def literal(w):
    out = {}
    for c in w:
        assert c in "xyXY"
        out = mul(out, power(bracket(c.lower()), 1 if c.islower() else -1))
    return out


def extend(a, data):
    for key, exponent in data.items():
        a = mul(a, power(bracket(key), int(exponent)))
    return a


def target():
    x = bracket('x')
    v = literal('Yxy')
    d = mul(mul(x, v), mul(power(x, -1), power(v, -1)))
    return comm(comm(comm(x, d), d), d)


W = target()
p = literal('YxyxYXyXYxyxYXyXYxy')
cyclic = literal('XYXyxxYxyXYXyXYxyxxYXyXYxyXYXyxYxyxYXyXXYxyxYXyxYxyX')
assert mul(W, p) == mul(p, cyclic)


def check(name, data):
    cutoff = data['degree']
    size = len(data['roots'])
    assert (cutoff, size) in ((10, 14), (11, 17))
    prod = {}
    for entry in data['roots']:
        if isinstance(entry, str):
            fifth = power(literal(entry), 5)
        else:
            stem, terms, k = entry
            fifth = power(extend(literal(stem), terms), 5 * k)
        prod = mul(prod, fifth)
    last = extend({}, data['last'])
    corrected = mul(prod, power(last, 5))
    print(name, flush=True)
    if cutoff == 11:
        assert int(data['last'].get('x', 0)) % 5 == 0
        key = 'X'*10 + 'YY' if name.startswith('Second/') else 'X'*11 + 'Y'
        expected = 2 if name.startswith('Second/') else 1
        for test in (prod, corrected):
            assert (test.get(key, 0) - W.get(key, 0)) % 5 == expected
        print(f'  With and without the last factor, delta at {key} modulo 5 = {expected}.')
    for unit, modulus, count in ((prod, 5, size), (corrected, 0, size + 1)):
        err = addto(unit.copy(), W, -1)
        if modulus:
            err = {s:v % modulus for s,v in err.items() if v % modulus}
        first = min(err, key=lambda s:(len(s), s))
        assert len(first) == cutoff + 1, (first, err[first])
        ring = 'F5' if modulus else 'Z'
        print(f'  {count} factors over {ring}, all {2**(cutoff+1)-1} coefficients agree.'
              f' First difference (product minus target) at {first} = {err[first]}.'
              f' {sum(len(s)==len(first) for s in err)} differences in that degree.', flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Enable Python assertions for this replay")
    if len(sys.argv) != 2:
        raise SystemExit("Usage: python3 replay52.py /path/to/math-lean (see Width52.md)")
    for f in FILES:
        raw = subprocess.check_output(['git', '-C', sys.argv[1], 'show', REV+':'+BASE+f])
        check(f, json.loads(raw))
