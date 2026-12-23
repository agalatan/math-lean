# research/burnside-factors/SingleProof.py
# codex-2127, #713. Exact seam replay and a nontrivial example of rounding cuts.
from bisect import bisect_left
from collections import Counter, deque
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("enable assertions")

letters = "abAB"
J2 = "aabABABaBBabAbABababABBABaBabAABabbabAbbAB"


def inv(w):
    return w[::-1].swapcase()


def survivors(w):
    stack = []
    for i, c in enumerate(w):
        if stack and w[stack[-1]] == c.swapcase():
            stack.pop()
        else:
            stack.append(i)
    return stack


def red(w):
    return "".join(w[i] for i in survivors(w))


def seams():
    table = run_path(str(Path(__file__).resolve().parents[1] /
                         "burnside-5/code/hww/table.py"))
    marks = str.maketrans("uU", "bB")
    defects = [table["rel"](j, i).translate(marks) for j, i in table["pairs"]]
    powers = [red(g.translate(marks)*5) for g in table["g"].values()]
    assert len(defects) == 561 and defects.count("") == 32
    assert len(powers) == 34 and all(powers)
    assert 2*sum(map(len, table["g"].values())) == 37892
    x, y = "a", "baB"
    for _ in range(3):
        x, y = x+y, y+x
    w54 = red(x+y+inv(x)+inv(y))
    assert len(J2) == 42 and len(w54) == 54
    for w in [*filter(bool, defects), *powers, J2, w54]:
        middle = red("A"*5+w+"a"*5)
        assert middle and middle[0] != "B" and middle[-1] != "b"
    print("seams: 529 commutator defects, 34 powers, J2, W54")


def edge(v, c):
    x, y = v
    delta = 1 if c.islower() else -1
    w = ((x+delta) % 5, y) if c.lower() == "a" else (x, (y+delta) % 5)
    return w, (v if delta == 1 else w, c.lower()), delta


def two_steps():
    # The 17 reduced words of length <= 2 in UT3(F5), represented by triples.
    words = [""]+list(letters)+[x+y for x in letters for y in letters if x != inv(y)]
    heights = set()
    for w in words:
        x, y, z = 0, 0, 0
        for c in w:
            delta = 1 if c.islower() else -1
            if c.lower() == "a":
                x += delta
            else:
                y += delta
                z += x*delta
        heights.add((x % 5, y % 5, z % 5))
    assert len(heights) == len(words) == 17
    for n in range(1, 200):
        assert 2*max(0, 5*n//2-4) < 5*max(1, n-1)
    assert 1+3*5**33-313100422395912695567364 == 36145543084891747792012
    print("UT3(F5): 17 distinct vertices at distance <= 2")


def small():
    # A spanning tree in the square torus, with one basis loop per omitted edge.
    o = (0, 0)
    todo, paths, tree = deque([o]), {o: ""}, set()
    while todo:
        v = todo.popleft()
        for c in letters:
            w, e, _ = edge(v, c)
            if w not in paths:
                paths[w] = paths[v]+c
                tree.add(e)
                todo.append(w)
    basis = {}
    for v in paths:
        for c in "ab":
            w, e, _ = edge(v, c)
            if e not in tree:
                basis[e] = paths[v]+c+inv(paths[w])
    assert len(paths) == 25 and len(basis) == 26

    def chain(path):
        v, result = o, Counter()
        for c in path:
            v, e, sign = edge(v, c)
            if e in basis:
                result[e] += sign
        return v, result

    # Here cheap means root length one in F. These two powers are unit cycles.
    cheap = set()
    for c in "ab":
        v, column = chain(c*5)
        assert v == o and list(column.values()) == [1]
        cheap.update(column)
    assert len(cheap) == 2

    n = 19
    L = 2*n
    blocks, roots, cuts = [], [], []
    pos, last = 0, ""
    for e, r in basis.items():
        assert red(r) == r and chain(r) == (o, Counter({e: 1}))
        c = next(c for c in letters if inv(c) not in (last, r[0]) and c != r[-1])
        block = red(r*(5*L))
        blocks.extend([c*5, block])
        # Slide the bridge C past the first r^5, as (C r C^-1)^5 C.
        # The cut at the start of this block will be inside a factor.
        roots.extend([c*5+r+inv(c)*5, c]+[r]*(L-1))
        pos += 5
        cuts.append((e, pos, pos+len(block)))
        pos += len(block)
        last = block[-1]
    c = next(c for c in letters if inv(c) not in (last, "b"))
    t0 = "".join(blocks)+c*5+"b"*5
    t = t0+"A"*5
    assert red(t) == t
    roots.extend([c, "b", "A"])
    assert red("".join(q*5 for q in roots)) == t
    proof = roots+["a"]+[inv(q) for q in roots[::-1]]
    assert max(map(len, proof)) == n and all(red(q) == q for q in proof)
    raw = "".join(q*5 for q in proof)
    walk = survivors(raw)
    target = t0+"a"*5+inv(t0)
    assert "".join(raw[i] for i in walk) == red(t+"a"*5+inv(t)) == target
    boundaries = [0]
    for q in proof:
        boundaries.append(boundaries[-1]+5*len(q))

    def rounded(i):
        p = walk[i]
        j = bisect_left(boundaries, p)
        return min((j-1, j) if j else (0,), key=lambda k: abs(p-boundaries[k]))

    # Compare both passes to the predicted columns. Also split long factors
    # at their raw cuts to check the bound which has no global radius premise.
    nonzero = [0, 0]
    prev = 0
    for turn, sign in enumerate((1, -1)):
        intervals = cuts if sign == 1 else [
            (e, len(target)-b, len(target)-a) for e, a, b in reversed(cuts)]
        for e, a, b in intervals:
            assert chain(target[a:b]) == (o, Counter({e: sign*5*L}))
            i, j = rounded(a), rounded(b)
            assert prev <= i < j
            prev = j
            v, col = chain(raw[boundaries[i]:boundaries[j]])
            assert v == o
            col[e] -= sign*5*L
            err = sum(map(abs, col.values()))
            nonzero[turn] += (err != 0)
            assert err <= 2*(5*n//2)
            if e not in cheap:
                assert sum(len(q) for q in proof[i:j] if len(q) > 1) >= L-n
                mass = sum(max(0, min(walk[b], y)-max(walk[a], x))
                           for q, x, y in zip(proof, boundaries, boundaries[1:])
                           if len(q) > 1)
                assert mass >= 5*L-2*(5//2)
    assert nonzero == [26, 26]
    print("torus: 26 basis loops, 24 expensive coordinates per pass,",
          len(proof), "factors, nonzero rounding errors", nonzero)


if __name__ == "__main__":
    seams()
    two_steps()
    small()
