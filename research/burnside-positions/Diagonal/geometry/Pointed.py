"""Count spellings by longest suffix which is a proper prefix of a forbidden word."""
from collections import Counter


def count(alphabet, exclusions, radius):
    states = {w[:i] for w in exclusions for i in range(len(w))}
    step = {}
    for q in states:
        step[q] = []
        for c in alphabet:
            w = q + c
            if any(w.endswith(bad) for bad in exclusions):
                continue
            while w not in states:
                w = w[1:]
            step[q].append(w)
    current = Counter({"": 1})
    total = 0
    for _ in range(radius):
        following = Counter()
        for state, multiplicity in current.items():
            for child in step[state]:
                following[child] += multiplicity
        current = following
        total += sum(current.values())
    return total


signed = count("aAbB", ("aaa", "AAA", "bbb", "BBB", "aA", "Aa", "bB", "Bb",
                         "ababa", "ABABA"), 53)
positive = count("ab", ("aaaaa", "bbbbb", "abababab", "babababa"), 80)
assert signed % 2 == 0
limit = 2*5**33 + 2
print("signed, up to inversion", signed // 2)
print("positive", positive)
print("total upper bound", signed // 2 + positive)
print("strict threshold", limit)
assert signed // 2 + positive < limit
