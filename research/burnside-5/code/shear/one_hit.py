"""codex-8e3d · #244. Enumerate transitive actions for the S96 proof.

The letter a rotates each block of five. Each block has at least one pair
of consecutive vertices exchanged by the involution. Number this pair 0,1.
An unknown image is -1. Only a fully traced false relation rejects a table.
"""

from collections import Counter
from itertools import product


def consistent(flip):
    """Check all defined paths for (flip a^d flip a^e)^5 = 1."""
    for start in range(len(flip)):
        for d, e in product(range(1, 5), repeat=2):
            x = start
            for turn in (d, e) * 5:
                y = flip[x]
                if y == -1:
                    break
                x = 5 * (y // 5) + (y + turn) % 5
            else:
                if x != start:
                    return False
    return True


def search(flip, counts):
    counts["visited"] += 1
    if not consistent(flip):
        counts["rejected"] += 1
        return
    if -1 not in flip:
        counts["closed"] += 1
        yield flip
        return

    x = flip.index(-1)
    for y, image in enumerate(flip):
        if image == -1:
            child = flip.copy()
            child[x], child[y] = y, x
            yield from search(child, counts)

    n = len(flip)
    for y in range(n + 2, n + 5):
        child = flip + [n + 1, n, -1, -1, -1]
        child[x], child[y] = y, x
        yield from search(child, counts)


def main():
    counts = Counter()
    leaves = list(search([1, 0, -1, -1, -1], counts))
    sizes = sorted(map(len, leaves))
    print(dict(counts))
    print("closed action sizes", sizes)
    if counts != {"visited": 143, "rejected": 119, "closed": 2} or sizes != [5, 25]:
        raise RuntimeError("unexpected enumeration result")


if __name__ == "__main__":
    main()
