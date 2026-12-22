#!/usr/bin/env python3
"""Replay the one-letter overlap in S115. codex-8e3d, #584."""
from pathlib import Path
import runpy

here = Path(__file__).resolve().parent
tools = runpy.run_path(str(here / "adian-language.py"))
check, turn = tools["check"], tools["turn"]
words = runpy.run_path(str(here.parents[2] / "burnside-guide" / "words.py"))["WORDS"]

# Linear S114 proof. Each row gives the offset and root, with rise budget two.
steps = [
    (3, "A"), (17, "ab"), (16, "B"), (11, "bAb"), (5, "aBaBB"),
    (6, "bA"), (11, "bA"), (14, "BabA"), (24, "AAB"), (0, "a"),
    (23, "a"), (9, "aBa"), (14, "A"), (1, "AAbaabaBAb"), (18, "Baa"),
    (16, "A"), (19, "Ab"), (9, "a"), (11, "ABab"), (19, "B"),
    (4, "ABA"), (14, "bab"), (12, "BABAB"), (7, "ab"), (2, "ab"),
]
path = [words["J1"]]
for i, s in steps:
    path.append(turn(path[-1], i, s, 2))
check(not path[-1])
check([i for i, w in enumerate(path) if len(w) >= 50] == [8, 10])

left, peak, right = "BabABabABABAABA", "aBAbaBAbaBAABAABA", "aBAbaBAbaaabaaba"
prefix, suffix = path[8][:14], path[8][-19:]
check(path[7:10] == [prefix + v + suffix for v in (left, peak, right)])
check(len(prefix + suffix) == 33 and len(peak) == 17)
check(tools["inv"](("aBAb"*5)[10:]) < peak[:10])
check(turn(peak, 0, "aBAb", 0) == left)
check(turn(peak, 9, "BAA", 0) == right)
check(10 + 8 - len(peak) == 1)

# Shorten at the second site before changing the length of the prefix.
middle = turn(path[9], 22, "a", 2)
check(len(middle) == 48)
check(turn(middle, 0, "a", 2) == path[11])
path[10] = middle
check(max(map(len, path)) == 50 and max(map(len, path[:8] + path[9:])) == 49)
print("One peak at step 8. Two downward turns on 17 letters overlap in one letter.")
