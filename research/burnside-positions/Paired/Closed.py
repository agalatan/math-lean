"""codex-2f29. Sixteen-turn extension, conditional on the Shift replay.

Run with Python 3.10+ and the path to the repository root. This checks the
compatible sets, the two rounds of gluing and the rational calculation. Run
Shift/Replay.py separately to verify the recorded coset completions.
"""
from collections import defaultdict
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import sys


def largest(here, tw):
    raw = b"".join((here / f"cert-{i}.tsv").read_bytes() for i in range(1, 4))
    assert sha256(raw).hexdigest() == "f2b6db3ef5712fedca8d800726501c6965b2cdf79efe4ba42d85f62f22b78a1f"
    excluded = {line.split()[0] for line in raw.decode("ascii").splitlines()}
    singles = sorted(set(tw.first_rows()) - excluded)
    words, edges = tw.graph(singles, sorted(set(tw.comparisons(singles)) - excluded))

    def cliques(indices, mask):
        yield indices
        while mask:
            low = mask & -mask
            i = low.bit_length() - 1
            mask ^= low
            yield from cliques(indices + [i], mask & edges[i])

    def canonical(indices):
        return min(tuple(sorted(tw.canonical(tw.scale(words[i], j)) for i in indices))
                   for j in range(1, 5))

    weights = [len(set(tw.orbit(w))) for w in words]
    assert set(weights) <= {12, 24}
    winners = set()
    for indices in cliques([], 2**len(words)-1):
        size = sum(weights[i] for i in indices)
        if size < 48:
            continue
        if any("".join(canonical(group)) in excluded
               for n in range(2, len(indices)+1) for group in combinations(indices, n)):
            continue
        assert size == 48
        winners.add(canonical(indices))
    assert len(winners) == 3
    return sorted(winners)


def glued(words, target, tw):
    # Begin b on the last cyclic factor of a. Cancel k syllable pairs
    # at their join. Merge one pair on each side and rotate.
    out = set()
    for m in {len(w) for w in words}:
        for n in {len(w) for w in words}:
            k = (m+n-target)//2 - 1
            assert k >= 1 and k+2 <= min(m, n)
            table = defaultdict(list)
            for b in words:
                if len(b) == n:
                    table[b[:k]].append(b)
            for a in words:
                if len(a) != m:
                    continue
                for b in table[tw.scale(a[-k:][::-1], 4)]:
                    x = (int(a[-k-1]) + int(b[k])) % 5
                    y = (int(a[0]) + int(b[-1])) % 5
                    if x and y:
                        v = str(y) + a[1:-k-1] + str(x) + b[k+1:-1]
                        assert len(v) == target
                        out.update(tw.orbit(v))
    return out


def check(root):
    sys.path.insert(0, str(root / "research/burnside-5/code/shift"))
    import twelve as tw
    import integral as it
    powers = {(str(i)+str(j))*5 for i in range(1, 5) for j in range(1, 5)}
    results = []
    for group in largest(root / "research/burnside-positions/Shift", tw):
        words = powers | {x for w in group for x in tw.orbit(w)}
        assert len(words) == 64
        counts = []
        for _ in range(2):
            words |= glued(words, 14, tw) | glued(words, 16, tw)
            counts.append(tuple(sum(len(w) == n for w in words) for n in [14, 16]))
        print(*group, counts)
        results.append(counts[-1][1])
    assert sorted(results) == [992, 1088, 1088]

    p = [[1], [0, 1]]
    for j in range(2, 17):
        p.append(it.add([0] + p[-1], p[-2], -5 if j == 2 else -4))
    c = it.even(p[16])
    for j in range(2, 16, 2):
        c = it.add(c, it.even(p[j]), -3)
    assert c == [131075, -1048576, 1376256, -688128, 168960, -22528, 1664, -64, 1]
    r = Q(511, 100)
    f = [Q(10, 3), -Q(5383, 900), 1]
    y = it.add(c, it.product([0, 25, -1], it.h(r), f, f), Q(1, 9))
    assert len(y) == 7 and y[-1] == Q(19490063, 135000)

    def bound(j):
        return it.expect(y, [1, 5, 45, 485, 5725, 71525, 929805 + 5*j])
    assert bound(36) == -Q(96332560987, 22781250) < 0
    assert bound(48) == Q(50502163444, 11390625) < 5*min(results)
    print("Shift", r, "upper expectations", bound(36), bound(48))


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) != 2:
        raise SystemExit("Run python3 -B Closed.py PATH_TO_REPO")
    check(Path(sys.argv[1]).resolve())
