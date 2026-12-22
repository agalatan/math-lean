# research/burnside-factors/MorseArcs.py
"""codex-2127 · #620. Extend the exact S128 charges to a distinguished path."""
from itertools import product
from pathlib import Path
import re
from runpy import run_path

source = Path(__file__).resolve().parents[1] / "burnside-5/code/shear/adian-endpoints.py"
g = run_path(str(source))
turns, cost = g["turns"], g["cost"]
charges = g["charges"](list(g["inequalities"]()))
assert len(charges) == 3200 and max(charges.values()) <= 30000
assert max(cost.values()) == 7329


def factors(w, n):
    return {w[j:j+n] for j in range(len(w)-n+1)}


a, b = "a", "b"
for _ in range(7):
    a, b = a+b, b+a
assert len(factors(a[:8], 2)) == 4
lengths = "".join(str(len(r[0])) for r in re.finditer(r"(.)\1*", a))[1:-1]
allowed = set("1121 1122 1211 1222 2112 2211 2221".split())
assert factors(lengths, 4) == allowed
assert {w[::-1] for w in allowed} == allowed
assert all(w[:2] != w[2:] for w in allowed)
language = {s for w in allowed for n in range(1, 5) for s in factors(w, n)}
assert all(factors(lengths, n) <= language for n in range(1, 5))


def extend(w, d):
    return w[-3:] + str(d) in language


def cover(i, s, sign, w="", total=0):
    """Start on edge i, next vertex type s. Emit every possible stopping cost."""
    assert len(w) < 40  # failure, never a truncation
    total += cost[i]
    yield w, total
    for residue, j in turns[i, s].items():
        d = (sign * residue) % 5
        if extend(w, d):
            yield from cover(j, 1-s, sign, w+str(d), total)


def mixed():
    for (i, s, away), charge in charges.items():
        t = 1-s
        p = g["opposite"](away)
        for sign, d in product((1, -1), (1, 2)):
            k = turns[i, t].get((p[t] - sign*d) % 5)
            if k is None:
                continue
            # Read backwards from the junction on AC, forwards on AS.
            for word, ac in cover(k, s, -sign, str(d)):
                tail = word[::-1]
                for h in range(1, 5):
                    yield ac + charge + 6000*h
                    z = (sign*p[(t+h) % 2]) % 5
                    if not extend(tail, z):
                        break
                    tail += str(z)
                else:
                    raise AssertionError("five-edge AS arc")


bound = max(total for i, s in turns for sign in (-1, 1)
            for _, total in cover(i, s, sign))
junction = max(mixed())
assert bound == 11362 and junction == 56613 < 60000
print("AC / 1000, ACS / 2000:", bound, junction)

# Two different eight-turn return words based at 211.
codes = ("21122211", "22211211")
for code in codes:
    assert ("211"+code).endswith("211")
    assert factors("211"+code, 4) <= allowed
print("return words", codes)
