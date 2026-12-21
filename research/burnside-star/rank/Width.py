"""codex-8e3d · #242. Required length-five cells for the two signed targets."""
from itertools import product
import json
from pathlib import Path
import subprocess

from Cut import J2, K, Y1, Y2, rotate, translations


def types(n):
    # A cyclic inverse pair or a run of three equal letters shortens in C5*C5.
    ans = set()
    for letters in product("aAbB", repeat=n):
        if any(letters[i] == letters[i-1].swapcase() or
               (n >= 3 and letters[i] == letters[i-1] == letters[i-2])
               for i in range(n)):
            continue
        w = "".join(letters)
        ans.add(min(r[i:]+r[:i] for r in (w, w[::-1].swapcase()) for i in range(n)))
    return sorted(ans)


def rows(words):
    central = Path(__file__).resolve().parents[2] / "burnside-joint/code/Central.mjs"
    code = """
import {coords} from """ + json.dumps(central.as_uri()) + """
const spell = {a:"x", b:"y", A:"X", B:"Y"}
const words = JSON.parse(process.argv[1])
console.log(JSON.stringify(words.map(w=>coords([...w].map(c=>spell[c]).join('')))))
"""
    raw = subprocess.check_output(["node", "--input-type=module", "-e", code,
                                   json.dumps(words)], text=True)
    return [tuple(map(int, x[:23])) for x in json.loads(raw.splitlines()[-1])]


def sub(a, b, t=1):
    return tuple((x-t*y) % 5 for x, y in zip(a, b))


def weight(x):
    return min(x, 5-x)


def check():
    T = "AABAb AABab AAbAB AAbaB".split()
    typ = types(5)
    assert len(typ) == 16
    powers = [w*5 for n in range(1, 5) for w in types(n)]
    j, y, z, *allrows = rows([J2, Y1*5, Y2*5] + [w*5 for w in typ] + powers)
    # Slots 2,3 admit powers of a root or its square. Slots 4..12
    # each come from a single short type.
    for q, r in zip(powers, allrows[len(typ):]):
        if any(r[2:]):
            assert sum(bool(c) for c in r) == 1
            k = next(i for i, c in enumerate(r) if c)
            assert k < 13 and (r[k] == 1 or (k < 4 and r[k] == 2))
            assert 5*(2 if k < 4 else 3 if k < 8 else 4) <= len(q)
    matrix = dict(zip(typ, allrows))
    basis = [next(w for w in typ if matrix[w][13:] == tuple(int(i == k) for k in range(10)))
             for i in range(10)]
    free = sorted(set(typ)-set(basis))
    assert len(free) == 6

    def charge(word):
        v = translations(word)
        assert all(c % 5 == 0 for u in v for c in u)
        return sum(sum(u) for u in v)//5 % 5

    assert charge(J2) == 2
    assert not charge(Y1*5) and not charge(Y2*5)
    charges = {w: charge(w*5) for w in typ if w not in T}
    for w in T:
        v = translations(w*5)
        orbit = set()
        for i in K:
            a = rotate(v[0]+(0,), i)
            orbit.add(tuple(c-a[4] for c in a[:4]))
        assert set(v) <= orbit
        assert len({tuple(c % 5 for c in u) for u in orbit}) == 5
    for target, expected in ((sub(j, y), (11, 13, 18, 18, 21)),
                             (sub(j, z, -1), (11, 14, 20, 22, 22))):
        best = (100,)*5
        for vals in product(K, repeat=6):
            coeff = dict(zip(free, vals))
            rem = target
            for w in free:
                rem = sub(rem, matrix[w], coeff[w])
            coeff.update(zip(basis, rem[13:]))
            for w in basis:
                rem = sub(rem, matrix[w], coeff[w])
            assert not any(rem[13:])
            assert len({coeff[w] for w in T}) == 1
            assert sum(v*coeff[w] for w, v in charges.items()) % 5 == 3
            n = sum(weight(coeff[w]) for w in charges)
            t = sum(weight(coeff[w]) for w in T)
            assert n >= 7
            n5 = n + max(t, 4)
            n4 = n5 + sum(map(weight, rem[8:13]))
            n3 = n4 + sum(map(weight, rem[4:8]))
            n2 = n3 + sum(bool(c) for c in rem[2:4])
            v = (n5, n4, n3, n2, n2 if n5 == 11 else 100)
            best = tuple(map(min, best, v))
        assert best == expected
        print("".join(map(str, target[13:])), "lower bounds", best)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check()
