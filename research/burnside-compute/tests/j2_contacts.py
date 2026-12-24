#!/usr/bin/env python3
"""First light-brick layer of J2 vs Y1^5 and Y2^-5 (codex-8e3d).

Run with python3 -B j2_contacts.py. No solver code or stored results needed.
Counts are exact for the specified one-step contact rule, before ranking.
They give no obstruction to longer paths or to the ordinary identity.
"""
from itertools import product


def inv(w):
    return w[::-1].swapcase()


def theta(w):
    # tau_b(w^-1), an involutive antihomomorphism.
    return w[::-1].translate(str.maketrans("aA", "Aa"))


def rotations(w):
    return {w[k:] + w[:k] for k in range(len(w))}


def key(w):
    return min(rotations(w), default="")


def cyclic_reduce(w):
    stack = []
    for c in w:
        if stack and stack[-1] == c.swapcase():
            stack.pop()
        else:
            stack.append(c)
    i = 0
    while 2 * i < len(stack) and stack[i] == stack[-1-i].swapcase():
        i += 1
    return "".join(stack[i:len(stack)-i])


def check(condition, context):
    if not condition:
        raise AssertionError(context)


J = "aabABABaBBabAbABababABBABaBabAABabbabAbbAB"
P = "AABAAbaaBaabb" * 5
Q = inv("AABAAbbaaBaab") * 5
ROOTS = {r for n in range(1, 6) for letters in product("abAB", repeat=n)
         if cyclic_reduce(r := "".join(letters)) == r and len(rotations(r)) == n}
# Exceptional four cyclic types from research/burnside-star/rank/Cut.md §2.
T = {r for base in ("AABAb", "AABab", "AAbAB", "AAbaB")
     for s in (base, inv(base)) for r in rotations(s)}


def layer(seed):
    # Try every insertion directly, counting cancellations at BOTH seams.
    # Neither piece disappears on these seeds (checked below). Thus cancelled
    # letters form a single circular interval. Rotating both the cut and root
    # puts the full interval at the prefix, as required by the light trie.
    out = {}
    for w in rotations(seed):
        for r in ROOTS:
            power = inv(r) * 5
            child = cyclic_reduce(power + w)
            contact = (len(power) + len(w) - len(child)) // 2
            check(contact < min(len(power), len(w)), (seed, r, "piece consumed"))
            if contact < (1 if len(r) <= 2 else 2):
                continue
            tag = (len(r), r in T)
            check(out.setdefault(key(child), tag) == tag, (seed, r, "mixed types"))
    check(key(seed) not in out, "seed loop")
    check({key(theta(x)): t for x, t in out.items()} == out, "theta closure")
    return out


def counts(words):
    partners = {w: key(theta(w)) for w in words}
    check(set(partners.values()) == words, "missing theta partner")
    fixed = sum(w == partner for w, partner in partners.items())
    orbits = len({min(w, partner) for w, partner in partners.items()})
    check(2 * orbits == len(words) + fixed, "theta orbit count")
    return len(words), orbits


def row(children, cap):
    words = {w for w in children if len(w) <= cap}
    five = {w for w in words if children[w][0] == 5}
    exceptional = {w for w in words if children[w][1]}
    return counts(words) + counts(five) + counts(exceptional)


def main():
    check([sum(len(r) == k for r in ROOTS) for k in range(1, 6)] == [4, 8, 24, 72, 240],
          "primitive cyclic light roots")
    check(len(ROOTS) == 348 and len(T) == 40 and T <= ROOTS, "root counts")
    for w, offset in ((J, 31), (P, 11), (Q, 1)):
        check((w + w).find(theta(w)) == offset, (w, "theta offset"))
    check((Q + Q).find(P.swapcase()) == 8, "letterwise inversion")
    left, first, second = map(layer, (J, P, Q))
    check({key(x.swapcase()): t for x, t in first.items()} == second, "right layers")
    expected = {
        76: (42, 22, 0, 0, 0, 0),
        80: (68, 36, 8, 4, 6, 3),
        82: (114, 60, 22, 12, 8, 4),
        84: (152, 80, 60, 32, 8, 4),
        86: (262, 136, 170, 88, 26, 13),
    }
    print("348 roots. Each pair counts cyclic words and theta orbits.")
    print("cap seed all theta five theta T theta")
    for cap, right in expected.items():
        for name, children in (("J2", left), ("Y1^5", first), ("Y2^-5", second)):
            result = row(children, cap)
            check(result == ((876, 443, 564, 284, 100, 50) if name == "J2" else right),
                  (name, cap, result))
            print(cap, name, *result)
    check(row(first, 79)[2] == row(second, 79)[2] == 0, "first five at 80")
    check(len(left) == 876 and len(first) == len(second) == 262, "uncapped layers")
    print("All checks passed.")


if __name__ == "__main__":
    main()
