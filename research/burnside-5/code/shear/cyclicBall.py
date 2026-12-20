"""codex-8e3d · #158. Triangle words in the ordinary group, CUBICBALL.md."""

from collections import Counter, defaultdict
from itertools import product

from quarterRows import canonical, collect, inv, red, shift
from cyclicRows import EIGHT, SEVEN, key as row_key


def words(letters, n):
    for k in range(n + 1):
        for v in product(letters, repeat=k):
            yield "".join(v)


def ball():
    # Bound from above with no cyclic hypothesis. Join equal words in
    # the radius-six list, keeping the shortest representative encountered.
    alphabet = "gstGST"
    rels = {x + inv(x) for x in alphabet} | {w * 5 for w in words(alphabet, 2) if w}
    rels |= {"tsg", "sgt", "gts", "GST", "STG", "TGS"}
    rewrites = defaultdict(set)
    for r in rels:
        for i in range((len(r) + 1) // 2, min(len(r), 6) + 1):
            rewrites[r[:i]].add(inv(r[i:]))

    parent = {w: w for w in words(alphabet, 6)}

    def find(w):
        while parent[w] != w:
            parent[w] = parent[parent[w]]
            w = parent[w]
        return w

    for w in parent:
        for i in range(len(w)):
            for j in range(i + 1, len(w) + 1):
                for v in rewrites.get(w[i:j], ()):
                    x = find(w)
                    y = find(w[:i] + v + w[j:])
                    if (len(x), x) < (len(y), y):
                        parent[y] = x
                    else:
                        parent[x] = y

    return [w for w in parent if len(w) <= 6 and find(w) == w]


# Noncommutative augmentation ideal through degree three, over F_5.
# Store the 14 positive-degree coefficients of a unit of constant term 1.
MONOMIALS = list(words("gs", 3))[1:]


def multiply(a, b):
    out = {}
    for w in MONOMIALS:
        z = a.get(w, 0) + b.get(w, 0)
        for i in range(1, len(w)):
            z += a.get(w[:i], 0) * b.get(w[i:], 0)
        out[w] = z % 5
    return out


def key(a):
    return tuple(a.get(w, 0) for w in MONOMIALS)


def images(reps):
    gens = {c: {c: 1} for c in "gs"}
    for c in "gs":
        gens[c.upper()] = {c: 4, c * 2: 1, c * 3: 4}
    gens["t"] = multiply(gens["G"], gens["S"])
    gens["T"] = multiply(gens["s"], gens["g"])
    for c in "gst":
        assert key(multiply(gens[c], gens[inv(c)])) == key({})

    queue = [{}]
    seen = {key({})}
    for x in queue:
        for c in "gs":
            y = multiply(x, gens[c])
            if key(y) not in seen:
                queue.append(y)
                seen.add(key(y))
    assert len(queue) == 5**5

    def evaluate(w):
        x = {}
        for c in w:
            x = multiply(x, gens[c])
        assert key(x) in seen
        return key(x)

    table = defaultdict(list)
    for w in reps:
        table[evaluate(w)].append(w)
    return table, evaluate


def markings():
    for a, b in ("ab", "ba"):
        for x, y in product((a, inv(a)), (b, inv(b))):
            z = inv(x) + inv(y)
            for g, s, t in ((x, y, z), (y, z, x), (z, x, y)):
                m = {"g": g, "s": s, "t": t}
                yield m | {inv(c): inv(v) for c, v in m.items()}


def row_match(w, target, cycle_only=False):
    # Return to a row of a under b. We need a zero net b shift mod 5
    # only in the marking used to exhibit a particular witness.
    for i, m in enumerate(markings()):
        if cycle_only and i >= 3:
            break
        v = red("".join(m[c] for c in w))
        if (v.count("b") - v.count("B")) % 5:
            continue
        row = collect(v)
        if len(row) < 3:
            continue
        r = cyclic_reduce(row)
        if len(r) == len(target) and any(canonical(shift(r, i)) == target for i in range(5)):
            return True
    return False



def cyclic_reduce(w):
    w = red(w)
    while len(w) > 1:
        if w[0] == inv(w[-1]):
            w = w[1:-1]
        elif len(w) > 2 and (w[:2] == w[-1]*2 or w[-2:] == w[0]*2):
            w = red(w[-1] + w[:-1])
        else:
            break
    return w


def options(w):
    result = set()
    for m in markings():
        v = red("".join(m[c] for c in w))
        if (v.count("b") - v.count("B")) % 5 == 0:
            result.add(row_key(cyclic_reduce(collect(v))))
    return result


def sixth(table):
    # For equal class-three images compare a new representative with
    # each retained one, dropping it only on an exponent-five identity.
    laws = {"", "ABCDE"}
    tests = Counter()
    unresolved = Counter()
    endpoints = set()
    dropped = 0
    retained = 0
    pairs = 0
    for words in table.values():
        keep = []
        for x in words:
            pending = []
            for y in keep:
                choices = options(x + inv(y))
                if choices & laws:
                    dropped += 1
                    break
                valid = [r for r in choices if len(r) <= 6 or r in SEVEN or r in EIGHT
                         or r == "AbAbCbAe"]
                if valid:
                    pending.append((tests, min(valid, key=lambda a: (len(a), a)), y))
                else:
                    # Use only rotation and inversion in the triangle alphabet.
                    pending.append((unresolved, canonical(x + inv(y)), y))
            else:
                for counts, test, y in pending:
                    counts[test] += 1
                    if counts is unresolved:
                        endpoints.update((x, y))
                keep.append(x)
        pairs += len(keep)*(len(keep)-1)//2
        retained += len(keep)
    assert (len(table), retained, dropped) == (2659, 5161, 1164)
    assert sum(tests.values()) == 3402
    assert len(endpoints) == 48
    assert unresolved == {"GGTgSSGsTTSt": 12, "GGsTSStGTTgS": 12}
    # The counts concern only retained words. A discarded one must never
    # have contributed an earlier comparison with a different word.
    assert pairs == 3426
    print("Radius six:", len(table), retained, sum(tests.values()), unresolved)


def main():
    all_reps = ball()
    assert len(all_reps) == 6325
    sixth(images(all_reps)[0])
    reps = [w for w in all_reps if len(w) <= 5]
    assert [sum(len(w) <= r for w in reps) for r in range(6)] == [1, 7, 31, 115, 415, 1471]
    table, evaluate = images(reps)
    assert Counter(map(len, table.values())) == {1: 1219, 2: 126}
    pairs = [p for p in table.values() if len(p) == 2]
    assert Counter((len(x), len(y)) for x, y in pairs) == {(4, 5): 54, (5, 5): 72}
    assert ["TsTg", "ggsTs"] in pairs
    assert len(list(markings())) == 24
    for x, y in pairs:
        assert row_match(y + inv(x), "AABeed", cycle_only=True), (x, y)
    print(f"{len(reps)} representatives, {len(table)} class-three values")
    print(f"All {len(pairs)} comparisons give AABeed after a change of row")

    # A conjugator for the two order-three elements in the split extension.
    rotation = str.maketrans("gstGST", "stgSTG")
    fixed, conjugators = [], []
    for w in reps:
        rho = w.translate(rotation)
        if evaluate(rho) == evaluate(w):
            fixed.append(w)
        if evaluate(rho) == evaluate(w + "G"):
            conjugators.append(w)
            assert row_match(rho + inv(w + "G"), "AABBACe")
    assert fixed == [""]
    assert conjugators == ["sTstG", "SgSGt"]
    assert len({evaluate(w) for w in conjugators}) == 2
    print("Both order-three comparisons give AABBACe:", *conjugators)


if __name__ == "__main__":
    main()
