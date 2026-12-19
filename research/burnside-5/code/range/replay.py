"""Replay the row cancellations from #84. No search or coset engine needed."""
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROW = "abcde"


def inv(word):
    return word[::-1].swapcase()


def shift(word, n):
    def letter(x):
        y = ROW[(ROW.index(x.lower()) + n) % 5]
        return y if x.islower() else y.upper()
    return "".join(map(letter, word))


def canonical(word):
    # Combine powers in the free product of the five cyclic groups.
    # A cyclic change preserves being a relator, including at the boundary.
    stack = []

    def push(a, n):
        if stack and stack[-1][0] == a:
            n += stack.pop()[1]
        if n % 5:
            stack.append((a, n % 5))

    for x in word:
        assert x in ROW + ROW.upper()
        push(ROW.index(x.lower()), 1 if x.islower() else -1)
    while len(stack) > 1 and stack[0][0] == stack[-1][0]:
        push(*stack.pop(0))
    if not stack:
        return ()
    versions = []
    for v in (stack, [(a, 5-n) for a, n in reversed(stack)]):
        for i, (start, _) in enumerate(v):
            versions.append(tuple(((a-start) % 5, n) for a, n in v[i:]+v[:i]))
    return min(versions)


def verify(file, twist, count):
    w = "b" + twist + "C"
    seeds = {canonical("a"*i + w + "A"*i + inv(w)) for i in (1, 2)}
    for size in (1, 2):
        for suffix in product(ROW + ROW.upper(), repeat=size-1):
            root = "a" + "".join(suffix)
            for k in range(5):
                seeds.add(canonical("".join(shift(root, j*k) for j in range(5))))

    known = set()
    lines = (HERE / file).read_text().splitlines()
    assert len(lines) == count
    for i, line in enumerate(lines, start=1):
        words = line.split()
        result = canonical(words[-1])
        if len(words) == 1:
            assert result in seeds, (i, line)
        else:
            left, right, _ = words
            assert canonical(left) in known and canonical(right) in known, (i, line)
            assert canonical(left + inv(right)) == result, (i, line)
        known.add(result)
    assert result in (canonical("abAB"), canonical("acAC"))
    print(file, len(lines), "lines, final row commutator", words[-1])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    verify("plus.txt", "a", 95)
    verify("minus.txt", "A", 106)
