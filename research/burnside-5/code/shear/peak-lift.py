#!/usr/bin/env python3
"""S116. The two-letter overhead is necessary. codex-8e3d, #586."""
from itertools import product


def check(test):
    if not test:
        raise AssertionError("S116 check failed")


def inv(w):
    return w[::-1].swapcase()


def reduce_word(w):
    t = ""
    for c in w:
        t = t[:-1] if t and t[-1] == inv(c) else t + c
    return t


def normal(w):
    return reduce_word(w) == w and all(c * 3 not in w for c in "abAB")


def neighbors(w):
    # S113 linear interval argument. At this height the matched prefix
    # determines the entire root. Redundant longer matches are included.
    d = 17 - len(w)
    check(0 <= d <= 1)
    for p in range(1, (2 * len(w) + d) // 5 + 1):
        m = (5 * p + 1 - d) // 2
        for i in range(len(w) - m + 1):
            s = w[i:i + p]
            if s[0] == inv(s[-1]):
                continue
            for k in range(m, min(5 * p, len(w) - i) + 1):
                if w[i:i + k] != (s * 5)[:k]:
                    break
                yield reduce_word(w[:i] + inv((s * 5)[k:]) + w[i + k:])


def joins():
    # A nonzero correction at a two- or three-syllable join costs one
    # extra letter on a double, apart from three equal single letters.
    for size in (2, 3):
        for row in product((-2, -1, 1, 2), repeat=size):
            total = sum(row)
            target = (total + 2) % 5 - 2
            diff = target - total
            if diff:
                check(abs(diff) == 5)
                if len(row) == 3 and abs(row[0]) == 1 and len(set(row)) == 1:
                    check(abs(row[0] + diff) == 4 and target != 0)
                else:
                    check(any(abs(v) == 2 and abs(v + diff) == 3 for v in row))


joins()
x = "aabbabAAbbabAABB"
y = "ABABBaaBABBaaBAb"
check(len(x) == len(y) == 16 and normal(x) and normal(y) and x != y)
z = "AAA" + x[2:-2] + "bbb"
check(len(z) == 18 and reduce_word("a" + z + inv(y) + "A") == "AAbbab" * 5)
ball = {x} | {
    x[:i] + inv(c) * 3 + x[i + 2:]
    for i, c in enumerate(x[:-1]) if x[i+1] == c
}
check(len(ball) == 7 and y not in ball)
check(set(neighbors(x)) == ball - {x})
for w in ball:
    check(reduce_word(w) == w and set(neighbors(w)) <= ball)
print("All joins checked. Peaks 16 and 18. At cap 17 exactly seven linear words.")
