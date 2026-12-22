#!/usr/bin/env python3
"""S113. Closed finite languages for fifth-power steps. codex-8e3d, #580."""
from collections import defaultdict
from functools import lru_cache as memo
from pathlib import Path
import runpy
import sys

sys.setrecursionlimit(5000)


def check(test):
    if not test:
        raise AssertionError("S113 check failed")


def inv(w):
    return w[::-1].swapcase()


def plain(w):
    a = ""
    for c in w:
        if a and a[-1] == inv(c):
            a = a[:-1]
        else:
            a += c
    return a


class Lang:
    """State 0 accepts nothing. An empty key marks acceptance at this state."""

    def __init__(self):
        self.nodes = []
        self.ids = {}
        self.node({})
        self.node({"": 0})

    def node(self, edges):
        k = tuple(sorted(edges.items()))
        if k not in self.ids:
            self.ids[k] = len(self.nodes)
            self.nodes.append(edges)
        return self.ids[k]

    def chain(self, w, end=1):
        for c in w[::-1]:
            end = self.node({c: end})
        return end

    def walk(self, i, w):
        for c in w:
            i = self.nodes[i].get(c, 0)
            if not i:
                break
        return i

    @memo(None)
    def merge(self, i, j):
        if i == j or j == 0:
            return i
        if i == 0:
            return j
        d = self.nodes[i].copy()
        for c, t in self.nodes[j].items():
            d[c] = self.merge(d.get(c, 0), t)
        return self.node(d)

    def minus(self, i, c):
        if c not in self.nodes[i]:
            return i
        row = self.nodes[i].copy()
        del row[c]
        return self.node(row)

    def active(self, i):
        seen = set()

        def go(a):
            if a in seen or not a:
                return
            seen.add(a)
            for c, b in self.nodes[a].items():
                go(b)

        go(i)
        return sorted(seen)

    def square(self, r):
        # Concatenate two copies. The first is prefix-free.
        new = {}
        for a in self.active(r):
            row = self.nodes[a]
            if "" in row:
                check(a == 1)
                new[a] = r
            else:
                new[a] = self.node({c: new[b] for c, b in row.items()})
                check(new[a] != r)
        return new[r]

    def profile(self, r):
        count, lo, hi = {}, {}, {}
        active = self.active(r)
        for i in active:
            row = self.nodes[i]
            check(bool(row))
            for c, j in row.items():
                if c:
                    check(len(c) == 1 and 0 < j < i and inv(c) not in self.nodes[j])
                else:
                    check(j == 0)
            count[i] = sum(count[j] if c else 1 for c, j in row.items())
            lo[i] = min(1 + lo[j] if c else 0 for c, j in row.items())
            hi[i] = max(1 + hi[j] if c else 0 for c, j in row.items())
        return len(active), count[r], lo[r], hi[r]

    def moves(self, i, limit, cap, building=False, square_min=None):
        """All starting states and periodic paths. In square mode check for two copies."""
        arcs = self.nodes

        @memo(None)
        def common(a, b):
            if a > b:
                return common(b, a)
            x, y = arcs[a], arcs[b]
            return max(
                (1 + common(v, y[c]) for c, v in x.items() if c and c in y), default=0
            )

        @memo(None)
        def reach(a):
            d = {a: 1}
            for c, b in arcs[a].items():
                if not c:
                    continue
                for j, k in reach(b).items():
                    m = (k << 1) & ((1 << (cap + 1)) - 1)
                    if m:
                        d[j] = d.get(j, 0) | m
            return d

        def pre(a, b, p):
            if not p:
                if a == b:
                    yield ""
                return
            for c, v in arcs[a].items():
                if c and ((reach(v).get(b, 0) >> (p - 1)) & 1):
                    for t in pre(v, b, p - 1):
                        yield c + t

        out = defaultdict(set)
        for a in self.active(i):
            for j, mask in reach(a).items():
                if a == j:
                    continue
                overlap = common(a, j)
                if square_min is None:
                    mask &= (1 << ((2 * overlap + limit) // 3 + 1)) - 1
                else:
                    mask &= ((1 << (overlap + 1)) - 1) & (-1 << square_min)
                while mask:
                    p = (mask & -mask).bit_length() - 1
                    mask -= 1 << p
                    for s in pre(a, j, p):
                        if s[0] == inv(s[-1]):
                            continue
                        v = s * 5
                        m = (5 * p + 1 - limit) // 2 if square_min is None else 2 * p
                        k = self.walk(j, v[p:m])
                        if not k:
                            continue
                        if square_min is not None:
                            raise AssertionError(("square", s))
                        for l in range(m, len(v) + 1):
                            if l == len(v):
                                out[a].add((v, "", k))
                                break
                            # Construction heuristic only. The final checks omit it.
                            if not building or self.minus(k, v[l]):
                                out[a].add((v[:l], inv(v[l:]), k))
                            k = arcs[k].get(v[l], 0)
                            if not k:
                                break
        common.cache_clear()
        reach.cache_clear()
        return out

    def prepend(self, w, b):
        # Split according to cancellation at the join, one letter at a time.
        for c in w[::-1]:
            z = self.nodes[b].get(inv(c), 0)
            t = self.minus(b, inv(c))
            b = self.merge(z, self.chain(c, t)) if t else z
        return b

    def grow(self, i, limit, cap, building=False):
        out = self.moves(i, limit, cap, building)
        done = {}
        for a in self.active(i):
            b = 1 if "" in self.nodes[a] else 0
            for c, t in self.nodes[a].items():
                if c:
                    b = self.merge(b, self.prepend(c, done[t]))
            for u, v, h in sorted(out.get(a, [])):
                b = self.merge(b, self.prepend(v, done[h] if building else h))
            done[a] = b
        return done[i]


def verify(name, w, limit, cap, expected, extra=(), cyclic=True):
    n = Lang()
    r = n.chain(w)
    # Only the construction has a period cutoff and pass limit.
    for _ in range(12):
        q = n.grow(r, limit, cap, building=True)
        if q == r:
            break
        r = q
    check(n.profile(r) == expected)
    _, _, short, long = expected
    for target in (w, *extra):
        check("" in n.nodes[n.walk(r, target)])
    # Recheck with the original suffixes, no heuristic filter and all possible periods.
    check(n.grow(r, limit, (2 * long + limit) // 5) == r)
    if cyclic:
        d = n.square(r)
        check(n.profile(d)[2:] == (2 * short, 2 * long))
        for i, words in n.moves(d, limit, (4 * long + limit) // 5).items():
            for u, v, h in words:
                check(v and n.walk(i, u) == h)
                check(all(n.walk(i, u[:j]) != r for j in range(1, len(u))))
        n.moves(d, limit, long // 2, square_min=(short + 4) // 5)
    print(name, "rise", limit, "states, words, min, max", expected)
    n.merge.cache_clear()


def turn(w, i, s, rise):
    m = (5 * len(s) + 1 - rise) // 2
    check(w[i : i + m] == (s * 5)[:m])
    v = plain(w[:i] + inv((s * 5)[m:]) + w[i + m :])
    check(len(v) <= len(w) + rise)
    return v


def candidates(w):
    for p in range(1, 11):
        m = (p * 5 + 1) // 2
        for i in range(len(w) - m + 1):
            if w[i : i + m - p] != w[i + p : i + m] or w[i] == inv(w[i + p - 1]):
                continue
            root = w[i : i + p]
            v = turn(w, i, root, 0)
            yield len(v), v, i, root


def main():
    U, V = "xyxyyxxyx", "yyxxyxxyxy"
    for _ in range(4):
        U, V = U + V, V + U
    W = U + inv(V)
    w = W
    for _ in range(25):
        size, v, i, s = min(candidates(w))
        check(size < len(w) and v[0] != inv(v[-1]))
        w = v
    check(len(W) == 304 and len(w) == 214)
    Z = w[19:] + w[:19]
    check(Z[83:95] == "XyxxyxYXYXyy")
    target = Z
    for offset, s, replacement in [
        (10, "y", "XyxxyxYXYXYYY"),
        (6, "YX", "XyxxyxxyxyxYY"),
        (1, "yxx", "XXXYXXYXyxYY"),
        (0, "X", "xxYXXYXyxYY"),
    ]:
        target = turn(target, 83 + offset, s, 1)
        check(target == Z[:83] + replacement + Z[95:])
    check(len(target) == 213)
    print("Z*", target)
    verify("W linear", W, 0, 9, (625, 643395944448, 214, 304), [w], cyclic=False)
    verify("W rotated", W[18:] + W[:18], 0, 9, (631, 750628601856, 214, 304))
    verify("Z", Z, 1, 7, (565, 9790754939684303929344, 213, 289), [target])
    words = runpy.run_path(
        str(Path(__file__).resolve().parents[3] / "burnside-guide" / "words.py")
    )["WORDS"]
    for name in ("E+", "E-", "J1", "J2"):
        verify(
            name, words[name], 2 if name.startswith("E") else 1, 12, (55, 64, 42, 48)
        )


if __name__ == "__main__":
    main()
