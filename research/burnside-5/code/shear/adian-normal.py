# codex-8e3d, #652
"""Two checks on Adian's five marks and the four 42-letter targets."""
from itertools import combinations
from pathlib import Path
from runpy import run_path

s = run_path(str(Path(__file__).with_name("adian-stabilizer.py")))
o = s["origin"]


def advance(v, t):
    return s["forward"][v, t] if t in "xy" else s["reverse"][v, t]


def reduce_d(w):
    out = []
    for l in w:
        c = l.lower()
        a = 1 if l == c else -1
        if out and out[-1][0] == c:
            a += out.pop()[1]
        a = (a + 2) % 5 - 2
        if a:
            out.append((c, a))
    return "".join((c if a > 0 else c.upper()) * abs(a) for c, a in out)


def read(w, v=o):
    at = v
    edges = []
    last = None
    for t in reduce_d(w):
        if last and last != t.lower():
            edges.append((at, 1 if last == "x" else -1))
        at = advance(at, t)
        last = t.lower()
    assert v == at
    return edges


hp = [(3, 3, 4), (1, 1, 4), (3, 2, 2), (1, 4, 0), (2, 1, 0)]
up = [(1, 2, 2), (3, 2, 1), (3, 3, 2)]
start = [(0, 0, 4), (0, 1, 3), (0, 1, 1), (0, 1, 0), (0, 3, 1)]
b = s["h_generators"]()
m = s["marks"]


def dest(v, w):
    for t in w:
        v = advance(v, t)
    return v


def pivots():
    def ends(v):
        return tuple((t, min(dest(v, t * i) for i in range(5))) for t in "xy")

    vertices = set(t for v in s["points"] for t in ends(v))
    assert len(vertices) == 54
    fixed = [(t, v) for t, v in vertices if advance(v, t) == v]
    assert len(fixed) == 5 and all(t == "y" for t, v in fixed)
    # Extend the transport path to a spanning tree avoiding eight pivots.
    parent = {t: t for t in vertices}

    def find(v):
        while parent[v] != v:
            v = parent[v]
        return v

    def add(edge):
        p, q = map(find, ends(edge))
        if p == q:
            return False
        parent[p] = q
        return True

    path = [o, dest(o, "y"), dest(o, "yxx")]
    assert len(set(hp + up)) == 8 and not set(hp + up).intersection(path + start)
    assert m[-1] == "yxxyXXY" and ("y", path[-1]) in fixed
    for v in path:
        assert add(v)
    for v in s["points"]:
        if v not in hp + up:
            add(v)
    assert len(set(map(find, vertices))) == 1

    def trace(word, marked, v=o):
        return [e for e in read(word, v) if e[0] in marked]

    for i, w in enumerate(m):
        assert trace(w, up + hp) == ([(up[i], (1, 1, -1)[i])] if i < 3 else [])
    for i, w in enumerate(b):
        assert trace(w, hp) == [(hp[i], 1 if i == 0 else -1)]
        assert trace("xy" * 5, hp, start[i]) == [(hp[i], 1 if i < 2 else -1)]
    print("D: 125 edges, 54 vertices, 5 nontrivial vertex groups, 8 pivots")


js = [
    w.translate(str.maketrans("abAB", "xyXY"))
    for w in [
        "aabAABaabABAbaBabABAbaaBAAbaaBAbABabaBAbAB",
        "aabaBAbABabaBAbAABAAbAABAbaBabABAbaBaabaaB",
        "aabAABaBBabAbbABababABABaBabAbABabbabABBAB",
        "aabABABaBBabAbABababABBABaBabAABabbabAbbAB",
    ]
]


def free(w):
    a = []
    for c in w:
        if a and a[-1] == c.swapcase():
            a.pop()
        else:
            a.append(c)
    return "".join(a)


def image(matrix, w, v=o):
    r = []
    for c in w:
        if c == "y":
            r.append(matrix.get(v, ""))
        v = advance(v, c)
        if c == "Y":
            r.append(matrix.get(v, "")[::-1].swapcase())
    return free("".join(r))


def fold(loops):
    edges, parent = [], [0]
    for w in loops:
        a = 0
        for i, t in enumerate(w):
            q = len(parent) if i + 1 < len(w) else 0
            if q:
                parent.append(q)
            edges.extend([(a, t, q), (q, t.swapcase(), a)])
            a = q

    def f(i):
        while parent[i] != i:
            i = parent[i]
        return i

    while True:
        g = {}
        for i, t, j in edges:
            k = g.setdefault(f(i), {}).setdefault(t, f(j))
            if f(k) != f(j):
                parent[max(f(k), f(j))] = min(f(k), f(j))
                break
        else:
            return g


def size(g):
    return len(g), sum(map(len, g.values())) // 2 + 1 - len(g)


def identify(g, i, j):
    parent = {v: v for v in g}

    def f(i):
        while parent[i] != i:
            i = parent[i]
        return i

    parent[i] = j
    while True:
        t = {}
        for i in g:
            for a, j in g[i].items():
                k = t.setdefault(f(i), {}).setdefault(a, f(j))
                if f(k) != f(j):
                    parent[f(k)] = f(j)
                    break
            else:
                continue
            break
        else:
            return t


def free_image():
    # Coordinates are (i,j,k) followed by the positive y edge label.
    table = """
001a 002b 003a 011B 012B 032b 033b 040A
043A 044B 100B 103aB 104A 110a 113a 114b
121A 122B 123A 130b 131b 200A 201a 202b
204B 210c 213C 232B 234b 241c 243C 300c
302A 310C 312C 330c 334ac 342C 410C 411C
414A 422c 430C 432a 440c 444c
"""
    labels = {tuple(map(int, t[:3])): t[3:] for t in table.split()}
    assert len(labels) == len(table.split()) and set(labels) <= set(s["points"])
    assert set("".join(labels.values())) <= set("abcABC")
    for q in ("x", "y", "xy", "xY"):
        for v in s["points"]:
            assert dest(v, q * 5) == v and not image(labels, q * 5, v)
    for w in m + b + js:
        assert dest(o, w) == o
    assert all(not image(labels, w) for w in m)
    words = [image(labels, w) for w in b + js]
    assert words == "Bacab BBcBab BAbbb BAbABC BAbbCC Baa AcA CCA CAC".split()
    print("G2:", words)
    for q, prefixes, targets in [
        ("xxy", ("xY", "xYYXY", "Xyx"), "abc"),
        ("xxY", ("y", "yx", "xYX"), "abc"),
        ("xyy", ("yyx", "y", "X"), "AbC"),
        ("xYY", ("xx", "x", "y"), "abc"),
    ]:
        for u, t in zip(prefixes, targets, strict=True):
            w = u + q * 5 + u[::-1].swapcase()
            assert dest(o, w) == o and image(labels, w) == t

    g = fold(words)
    assert size(g) == (8, 9)
    for u, row in g.items():
        for t, v in row.items():
            assert g[v][t.swapcase()] == u
    merged = [identify(g, i, j) for i, j in combinations(g, 2)]
    assert sum(size(t) == (1, 3) for t in merged) == 27
    (h,) = [t for t in merged if size(t) != (1, 3)]
    assert size(h) == (7, 10)
    assert all(size(identify(h, i, j)) == (1, 3) for i, j in combinations(h, 2))
    print("Joint graph (vertices, rank):", size(g), "only noncollapsed merge:", size(h))


if __name__ == "__main__":
    pivots()
    free_image()
