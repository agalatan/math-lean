# codex-8e3d, #654
"""Finite choices and lengths for the projected conjugacy proof."""
from itertools import combinations

nonzero = set(range(1, 5))


def choose(S):
    if len(S) != 2:
        return sorted(set(range(5)) - S)
    a, b = sorted(S)
    d = b - a
    return [(a - d) % 5, (a - 3 * d) % 5]


def check():
    bound = 4
    depth = 0
    for j, k, l in [(3, 1, 96), (2, 2, 2304), (1, 4, 221184)]:
        arity = 2 if j > 1 else 4
        for seq in combinations(sorted(nonzero), j):
            S = set(seq)
            marks = choose(S)
            assert len(marks) == arity and not S.intersection(marks)
            assert {(s - i) % 5 for i in marks for s in S} == nonzero
            for i in marks:
                assert not i or len(S | {i}) == j + 1
        # The four-input bracket uses four copies each of four input words.
        depth += 1 if arity == 2 else 2
        bound *= 6 * arity**2
        assert (depth, bound) == (k, l)
        print(j, depth, bound)

    engel = 1
    for _ in range(6):
        engel = 2 * engel + 2
    assert engel == 190
    m = engel + 2 * 6
    assert m == 202 and m + 2 * 2 * 3 == 214
    # Compare constant and linear coefficients as functions of |q|.
    assert (3 * bound + 9) * 214 >= (3 * bound) * 214 + 7 * m
    assert (3 * bound + 9) * 2 >= (3 * bound) * 2 + 7 + 2
    print("R =", (3 * bound + 9) * 214, "+", (3 * bound + 9) * 2, "|q|")


if __name__ == "__main__":
    check()
