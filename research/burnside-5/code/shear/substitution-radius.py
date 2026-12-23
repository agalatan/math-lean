"""codex-8e3d, #708. Based fifth powers in F(a,b), with no normal closure.

Run from the repository root with assertions. A missing path is a proof
of nonmembership because the inverse graph is folded, with no saturation.
"""
from collections import deque
from pathlib import Path
import runpy

if not __debug__:
    raise RuntimeError("Enable assertions")
LETTERS = "abAB"
J2 = "aabABABaBBabAbABababABBABaBabAABabbabAbbAB"


def inverse(w):
    return w[::-1].swapcase()


def reduced(w):
    return all(x.swapcase() != y for x, y in zip(w, w[1:]))


def words(n, w=""):
    if len(w) == n:
        yield w
        return
    for c in LETTERS:
        if not w.endswith(c.swapcase()):
            yield from words(n, w+c)


def tour(m):
    # All blocks are fifth powers and no free cancellation occurs.
    blocks = []
    last = ""
    for w in words(m):
        bridge = next(c for c in LETTERS if c.swapcase() not in (last, w[0]))
        r = next(c for c in LETTERS if c.swapcase() not in (w[0], w[-1]))
        blocks.extend([bridge*5, (w+r)*5])
        last = r
    bridge = next(c for c in LETTERS if c.swapcase() not in (last, "b"))
    blocks.extend([bridge*5, "b"*5])
    return "".join(blocks)


class Fold:
    def __init__(self):
        self.parent = []
        self.edges = []
        self.vertex()

    def vertex(self):
        v = len(self.parent)
        self.parent.append(v)
        self.edges.append({})
        return v

    def find(self, v):
        while self.parent[v] != v:
            self.parent[v] = self.parent[self.parent[v]]
            v = self.parent[v]
        return v

    def identify(self, p, q):
        todo = [(p, q)]
        while todo:
            u, v = todo.pop()
            u, v = sorted((self.find(u), self.find(v)))
            if u == v:
                continue
            self.parent[v] = u
            for c, t in self.edges[v].items():
                if c in self.edges[u]:
                    todo.append((self.edges[u][c], t))
                else:
                    self.edges[u][c] = t
            self.edges[v].clear()

    def add(self, w):
        v = 0
        for c in w:
            if c not in self.edges[v]:
                t = self.vertex()
                self.edges[v][c] = t
                self.edges[t][c.swapcase()] = v
            v = self.find(self.edges[v][c])
        self.identify(v, 0)

    def reads_loop(self, w):
        # Only use a freely reduced spelling for a negative test.
        v = 0
        for c in w:
            if c not in self.edges[v]:
                return False
            v = self.find(self.edges[v][c])
        return v == 0

    def missing(self):
        queue = deque([(0, "")])
        seen = {0}
        hit = None
        while queue:
            u, s = queue.popleft()
            for c in LETTERS:
                if c not in self.edges[u]:
                    if hit is None:
                        hit = s+c
                    continue
                v = self.find(self.edges[u][c])
                assert self.find(self.edges[v][c.swapcase()]) == u
                if v not in seen:
                    seen.add(v)
                    queue.append((v, s+c))
        assert len(seen) == sum(i == p for i, p in enumerate(self.parent))
        assert hit is not None
        return len(seen), hit


def shell(f, n):
    for k in (n-1, n):
        if not k:
            continue
        for u in words(k):
            # A negative raw-path test may be caused by free cancellation.
            # Cyclic reduction and the two seams are checked by a stack.
            w = "a" + u*5 + "A"
            s = []
            for c in w:
                if s and s[-1] == c.swapcase():
                    s.pop()
                else:
                    s.append(c)
            if not f.reads_loop(s):
                return u
    raise AssertionError("closed under conjugation")


def check_hww():
    table = runpy.run_path(str(Path(__file__).resolve().parents[1] / "hww/table.py"))
    defects = []
    for j, i in table["pairs"]:
        d = table["rel"](j, i).translate(str.maketrans("uU", "bB"))
        assert (not d) == (len(table["rows"].get((j, i), ())) == 1)
        if d:
            assert d[0] in "AB" and d[-1] in "ab"
            defects.append(d)
    assert len(defects) == 529
    c, d = "a", "baB"
    for _ in range(3):
        c, d = c+d, d+c
    w54 = table["reduce_word"](c+d+inverse(c)+inverse(d))
    assert len(w54) == 54
    for w in [*defects, J2, w54, "a"*5]:
        inner = table["reduce_word"]("A" + w + "a")
        assert inner and inner[0] != "B" and inner[-1] != "b"
    print("Verified 529 HWW defects and the three controls")


def check():
    check_hww()
    # Bound for the image in C5*C5, by signed letter cost.
    rank = 1 + 3*5**33
    count, one, two = 0, 4, 0
    for _ in range(53):
        count += one + two
        one, two = 2*(one+two), one
    assert count//2 < rank <= (count+one+two)//2
    print("radius 53", count//2, "rank", rank)
    assert rank - 313100422395912695567364 == 36145543084891747792012
    assert 5*54//2+1 == 136
    f = Fold()
    for n in range(1, 8):
        for u in words(n):
            if u < inverse(u):
                f.add(u*5)
        for k in range(1, n+1):
            for u in words(k):
                assert f.reads_loop(u*5)
        size, t = f.missing()
        assert reduced(t) and len(t) <= 5*n//2 + 1
        # The folded subgroup is invariant under every signed swap.
        end = t[-1]
        other = "a" if end.lower() == "b" else "b"
        t = t.translate(str.maketrans(end + end.swapcase() + other + other.upper(), "bBaA"))
        for w in (J2, "a"*5):
            z = t + w + inverse(t)
            assert reduced(z) and not f.reads_loop(z)
        v = tour(n)
        assert reduced(v + J2 + inverse(v))
        assert len(v) == 5*(4*3**(n-1)*(n+2)+2)
        u = shell(f, n)
        if n == 7:
            assert (t, u) == ("aaBaaBab", "aaabab")
            assert len("a" + u + "A") == 8
        print(n, size, t, u)


if __name__ == "__main__":
    check()
