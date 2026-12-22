# codex-8e3d, #612
"""Integer obstructions to the S126 inequalities, with no weight search."""
from collections import Counter
from itertools import combinations
from pathlib import Path
from runpy import run_path

core = run_path(str(Path(__file__).with_name('adian-cover.py')))
edges, _, turns = core['incidence'](core['fold'](core['words']()))
assert len(edges) == 100

# Each block starts with the types. See ADIANLIMITS.md for row formats.
certificates = """
11 21
1 S 330 0 2 1 5
1 S 337 1 2 1 3
1 S 342 0 1 1 1
1 S 344 1 1 1 5
1 S 138 0 2 1 5
1 S 145 1 2 1 3
1 S 150 0 2 1 4
1 S 156 0 1 1 2
1 S 106 0 2 1 2
1 S 321 0 2 1 3
1 S 325 1 2 1 3
1 C 330 0 212111222111122121112221211222211122

11 22
4 S 106 0 2 2 4
1 S 2 0 2 2 4
2 L 328 6 1 221
2 L 153 11 1 4333444343344
4 S 17 0 2 2 4
2 L 325 46 0 4433343344344433
2 L 86 48 0 21
2 L 97 86 0 2112
1 L 170 86 0 2112211
1 L 172 88 1 112211
4 L 333 176 0 211
2 S 326 0 2 2 4
4 S 338 0 2 2 4
4 S 24 0 1 1 4
1 S 168 0 1 1 3
4 S 324 0 1 1 3
2 S 53 1 1 1 6
1 S 85 1 1 1 2
2 S 94 1 1 1 4
2 S 155 1 1 1 4
1 S 167 1 1 1 3
4 S 167 1 1 1 4
4 S 172 1 1 1 3
2 S 335 1 1 1 4
5 S 2 0 2 2 3
1 S 181 0 2 2 5
5 S 181 0 2 2 6
4 S 12 1 2 2 3
2 S 328 1 2 2 3
3 C 2 1 1211122212111222143344433443444333
2 C 0 1 434334433343344343444333433443334444
2 C 1 1 111222112212221112112212111222121122
3 C 1 1 122211121122111222221211221112112212
3 C 1 1 221112221211122211221211221112112212

21 22
2 L 180 0 0 443344344433
2 L 180 0 0 4433443444334
1 L 86 8 0 211221
2 L 32 11 0 122122211
2 L 30 12 0 4433344433
1 L 90 19 1 22111211
1 L 324 30 0 -
2 L 325 46 0 443334334434443
2 L 324 90 0 -
1 L 324 101 0 -
2 S 14 0 2 1 4
2 S 21 0 2 1 3
4 S 48 0 2 1 4
2 S 103 0 2 1 6
7 S 138 0 2 1 5
7 S 150 0 2 1 5
2 S 165 0 2 1 3
10 S 330 0 2 1 5
10 S 342 0 2 1 3
5 S 2 1 2 1 4
1 S 3 1 2 1 3
4 S 29 1 2 1 6
3 S 30 1 2 1 1
2 S 85 1 2 1 3
1 S 85 1 2 1 4
1 S 96 1 2 1 4
7 S 145 1 2 1 3
2 S 169 1 2 1 4
2 S 25 1 2 1 5
1 S 324 1 2 1 1
10 S 325 1 2 1 3
2 S 332 1 2 1 4
12 S 337 1 2 1 3
2 S 4 0 2 2 4
3 S 181 0 2 2 5
1 S 181 0 2 2 6
2 S 326 0 2 2 3
5 S 157 1 2 2 5
5 C 2 1 1211122212111222143344433443444333
1 C 3 1 122211221222114344433443444334
4 C 0 1 4343344333433443121211221112112211
7 C 1 1 221112221211122211112212111222121122
4 C 1 1 111222112212221112221211221112112212
"""


def path(i, s, residues):
    assert i in edges and s in (0, 1)
    result = [i]
    for d in residues:
        assert 1 <= d <= 4
        i = turns[i, s][d]
        result.append(i)
        s = 1-s
    return result


def digits(word):
    return [] if word == '-' else list(map(int, word))


def check(block):
    header, *rows = block.splitlines()
    pair = tuple(header.split())
    upper, lower = Counter(), Counter()
    budget = required = 0
    counts = Counter()
    parity = Counter()
    for row in rows:
        multiplicity, kind, *args = row.split()
        n = int(multiplicity)
        assert n > 0
        counts[kind] += n
        if kind == 'S':
            i, s, a, b, length = map(int, args)
            assert (a, b) in {(1, 1), (2, 1), (2, 2)}
            assert f'{a}{b}' in pair and length >= 1
            arc = path(i, s, [(a, b)[(s+k) % 2] for k in range(length-1)])
            upper.update(arc*n)
            if length % 2:
                parity[a, b] += (1-2*s)*n
            budget += (20-6*length)*n
        elif kind == 'L':
            j, i, s = map(int, args[:-1])
            assert j != i
            ds = digits(args[-1])
            for start in (i, j):
                upper.update(path(start, s, ds)*n)
            budget += 20*n
        else:
            assert kind == 'C'
            i, s = map(int, args[:-1])
            ds = digits(args[-1])
            loop = path(i, s, ds)
            assert ds and len(ds) % 2 == 0 and loop[-1] == i
            lower.update(loop[:-1]*n)
            required += 12*n
    assert not any(parity.values())
    assert lower == upper and required > budget
    print(header, 'C S L:', counts['C'], counts['S'], counts['L'],
          'edges:', sum(lower.values()), 'lower:', required, 'upper:', budget)
    return pair


if __name__ == '__main__':
    tested = [check(block) for block in certificates.strip().split('\n\n')]
    assert tested == list(combinations(['11', '21', '22'], 2))
