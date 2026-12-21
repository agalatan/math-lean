# research/burnside-factors/RusTrace.py
"""codex-2127. Replay implications of paired laws, using no finite group table."""
from collections import Counter
import csv
from functools import lru_cache
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
CAT = HERE.parent / "burnside-infinity/shlepkin/Shlepkin-89.csv"


@lru_cache(None)
def orbit(word):
    """Digits are alternating syllables beginning on either mark."""
    assert word and len(word) % 2 == 0 and set(word) <= set("1234")
    def normalize(s):
        k = pow(int(s[0]), -1, 5)
        return "".join(str(int(x)*k % 5) for x in s)
    return min(normalize(w[i:] + w[:i])
               for w in (word, word[::-1]) for i in range(len(w)))


def reduce(seq):
    # Multiplication in C5 * C5 followed by cyclic reduction.
    st = []
    for mark, x in seq:
        if st and mark == st[-1][0]:
            x += st.pop()[1]
        if x % 5:
            st.append((mark, x % 5))
    while len(st) > 1 and st[0][0] == st[-1][0]:
        mark, x = st.pop()
        x = (x + st[0][1]) % 5
        if x:
            st[0] = (mark, x)
        else:
            st.pop(0)
    return orbit("".join(str(x) for _, x in st)) if st else ""


def row(r):
    l, h = r["left_vw"], r["right_vw"]
    def expand(s):
        assert set(s) <= {"v", "w"}
        return s.replace("v", "ab").replace("w", "ba")
    assert (expand(l), expand(h)) == (r["left_ab"], r["right_ab"])
    return reduce([(x, 1) for x in l] + [(x, -1) for x in h[::-1]])


def edge(line):
    # Any two of u, v, u v^{-1} imply the third. Keep multiplicities.
    u, v = line.split()
    a, b = orbit(u), orbit(v)
    product = reduce([(i % 2, int(x)) for i, x in enumerate(u)]
                     + [(i % 2, -int(x)) for i, x in reversed(list(enumerate(v)))])
    return tuple(s for s in (a, b, product)
                 if not (len(s) % 10 == 0 and s == s[:len(s)//5]*5))


def close(seed, edges):
    seen = {seed}
    while True:
        old = len(seen)
        for e in edges:
            missing = [s for s in e if s not in seen]
            if len(missing) == 1:
                seen.add(missing[0])
        if len(seen) == old:
            return seen


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    with (Path(sys.argv[1]) if len(sys.argv) > 1 else CAT).open() as f:
        rows = list(csv.DictReader(f))
    words = {int(r["catalogue_id"]): row(r) for r in rows}
    assert len(words) == len(rows) == 89
    edges = [edge(line) for line in (HERE / "RusTrace.txt").read_text().splitlines()]
    result = {}
    for w in set(words.values()):
        known = close(w, edges)
        result[w] = {i for i in words if words[i] in known}
    hit = {k: result[s] for k, s in words.items()}
    equivalent = lambda k: {i for i in hit[k] if k in hit[i]}
    marked = {int(r["catalogue_id"]) for r in rows if r["lean_finiteness_criterion"]}
    reaches27 = {k for k in words if 27 in hit[k]}
    assert len(marked) == 30
    assert reaches27 == marked | {278, 279, 1733, 1734, 1936}
    assert len(equivalent(1)) == 47
    assert equivalent(250) == {250, 251, 1859, 1893}
    assert hit[1] == equivalent(1) | equivalent(250)
    assert equivalent(1998) == {1998, 2036}
    assert reaches27 | hit[1] | equivalent(1998) | {29} == set(words)
    assert len(equivalent(25)) == 25 and hit[25] == set(words) - {29}
    print(len(edges), "products checked,", len(result), "initial orbits")
    print("Reach row 27:", sorted(reaches27))
    print("Equivalent to row 1:", sorted(equivalent(1)))
    print("Further consequences of row 1:", sorted(hit[1] - equivalent(1)))
    print("Distribution of counts reached:", sorted(Counter(map(len, hit.values())).items()))


if __name__ == "__main__":
    main()
