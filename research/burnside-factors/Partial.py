# research/burnside-factors/Partial.py
"""codex-2127, #478. Coset loop adapted from TripleRows.py and
codex-8e3d's Coset125.py. Run with Python 3 and NumPy.
"""
from collections import Counter
from itertools import product, combinations_with_replacement
import numpy as np

if not __debug__:
    raise SystemExit("Enable assertions for the coset check")


def inv(w):
    return w[::-1].swapcase()


def power(w, k):
    return w*k if k>=0 else inv(w)*(-k)


def reduce_word(word):
    stack = []
    for c in word:
        if stack and c == inv(stack[-1]):
            stack.pop()
        else:
            stack.append(c)
    return "".join(stack)


def cosets(generators, relators, alphabet):
    width = len(alphabet)
    parent = [0, 1]  # 0 means missing, 1 names H
    edges = [[0] * width, [0] * width]

    def root(i):
        while parent[i] != i:
            i = parent[i]
        return i

    def loop(base, word):
        i = root(base)
        for letter in word:
            c = alphabet.index(letter)
            j = root(edges[i][c])
            if not j:
                # A fresh name for the actual endpoint, possibly named before.
                j = len(parent)
                assert j < 260000
                parent.append(j)
                edges.append([0] * width)
                edges[i][c] = j
                edges[j][c ^ 1] = i
            i = j

        # The word fixes the starting coset. Equivalent names have equal
        # successors under each letter, so merge those recursively as well.
        pending = [(base, i)]
        while pending:
            i, j = sorted(map(root, pending.pop()))
            if i == j:
                continue
            parent[j] = i
            for c, target in enumerate(edges[j]):
                if target:
                    if edges[i][c]:
                        pending.append((edges[i][c], target))
                    else:
                        edges[i][c] = target

    def follow(i, word):
        for letter in word:
            i = root(edges[i][alphabet.index(letter)])
            assert i
        return i

    for word in generators:
        loop(1, word)
    i = 1
    while i < len(parent):
        if root(i) == i:
            for word in relators:
                loop(i, word)
        i += 1

    # Every word now has a path from 1, so these rows cover all actual cosets.
    live = {i for i in range(1, len(parent)) if root(i) == i}
    for i in live:
        for letter in alphabet:
            assert follow(i, letter + letter.swapcase()) == i
        for word in relators:
            assert follow(i, word) == i
    for word in generators:
        assert follow(1, word) == 1
    indices = {v: j for j, v in enumerate(sorted(live))}
    return {c: np.array([indices[follow(i,c)] for i in indices], dtype=np.int32)
            for c in alphabet}


def evaluate(table, word):
    p = np.arange(len(table["u"]), dtype=np.int32)
    for c in word:
        p = table[c][p]
    return p


def commutes(p, q):
    return np.array_equal(q[p], p[q])


def enumerate_group(table, order):
    # Right actions. The product p q is q[p].
    steps = [p for c, p in table.items() if c.islower()]
    one = evaluate(table, "")
    group = [one]
    seen = {one.tobytes()}
    for p in group:
        for q in steps:
            r = q[p]
            if r.tobytes() not in seen:
                group.append(r)
                seen.add(r.tobytes())
                assert len(group) <= order
    assert len(group) == order
    centre = [p for p in group if all(commutes(p, q) for q in steps)]
    assert len(centre) == 5
    return group, centre


def dependent():
    indices = Counter()
    for j, k in product([-1, 2, -2], repeat=2):
        m = power("u", -k) + power("uv", j)
        rels = [m+"v"+inv(m)+"V"]
        rels += [w*5 for w in ["u","v","uv","uV","uuv","uuV"]]
        table = cosets(["u"], rels, "uUvV")
        index = len(table["u"])
        indices[index] += 1
        if j != k:
            assert index == 5
            continue
        assert index == 625
        group, _ = enumerate_group(table, 3125)
        for word in ["u","uv"]:
            p = evaluate(table, word)
            assert sum(commutes(p, q) for q in group) == 25
    print("Dependent indices", indices)


def plane(table, x, y):
    p, q = evaluate(table, x), evaluate(table, y)
    assert commutes(p, q)
    return [evaluate(table, x*i+y*j) for i, j in product(range(5), repeat=2)]


def exceptional(table):
    _, centre = enumerate_group(table, 15625)
    left = plane(table, "u", "w")
    right = plane(table, "v", "Wuvuv")
    lm = [m[l] for l in left for m in right]
    r = evaluate(table, "uv")
    one = evaluate(table, "")

    def cyclic(x):
        return [one, x, x[x], x[x[x]], x[x[x[x]]]]

    for kernel in [[one], centre]:
        hits = {z[x].tobytes() for x in lm for z in kernel}
        assert len(hits) == 625*len(kernel)
        line = {z[x].tobytes() for x in cyclic(r) for z in kernel}
        counts = Counter()
        for s in lm:
            if s.tobytes() in line:
                continue
            if not any(np.array_equal(s[r], z[r[s]]) for z in kernel):
                continue
            # Every possible independent s in the target occurs here.
            n = sum(q[p].tobytes() in hits for p in cyclic(r) for q in cyclic(s))
            counts[n] += 1
            assert n <= 9
        print("Kernel size", len(kernel), "partner counts", counts)


def independent():
    indices = Counter()
    pairs = sorted(product([1, -1, 2, -2], repeat=2))
    for (i,j), (k,l) in combinations_with_replacement(pairs, 2):
        t = "Wuvuv"
        third = inv("uv"*3)+power("u",i)+power("w",j)+power("v",k)+power(t,l)
        rels = ["uwUW", "v"+t+"V"+inv(t), reduce_word(third)]
        roots = ["u","v","w","uv","uV","uuv","uuV"]
        if (i,j,k,l) == (-1,-2,-1,-2):
            roots += ["Uw","UwV","wuV"]
        else:
            roots += ["uwv","wV","wv","Uwv"]
        table = cosets(["u","w"], rels+[w*5 for w in roots], "uUvVwW")
        index = len(table["u"])
        indices[index] += 1
        if (i,j,k,l) == (2,-2,2,-2):
            assert index == 625
            exceptional(table)
        else:
            assert index <= 25
    print("Independent indices", indices)


if __name__ == "__main__":
    dependent()
    independent()
