# research/burnside-factors/PartnerInverse.py
# codex-2127, #703. Exact checks for PartnerInverse.md.
from collections import deque
from contextlib import redirect_stdout
from functools import lru_cache
from io import StringIO
from itertools import product
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("run with assertions enabled")

with redirect_stdout(StringIO()):
    four = run_path(str(Path(__file__).with_name("PartnerFour.py")))
s = four["s"]
depth = four["depth"]
inv, free = four["prior"]["inv"], four["prior"]["free"]
R = range(1, 5)


def runs():
    # Use the S147 input installed in the S139 functions' own namespace.
    env = s["score"].__globals__
    phases = s["P"]
    assert env["A"] == s["A"] and env["P"] == phases
    turn = env["defects"](12)
    graph = {i: [] for i, t in turn}
    for (i, t), options in turn.items():
        graph[i].extend(options.items())
    assert len(graph) == 48 and all(graph.values())

    # Units of 1/8. In the D phase p the last endpoint is one shift ahead.
    def reserve(i, d, p, start):
        if i % 2 and len(p) == 2 and 2*p[0 if start else 1] % 5 == d:
            return 8*6
        return 8*13

    def cost(p):
        return 8*(12//len(p)) + 1

    dist = {}
    for i, steps in graph.items():
        for d, j in steps:
            for p in phases:
                k = j, p
                a = reserve(i, d, p, True) - cost(p)
                dist[k] = min(a, dist.get(k, a))
    destinations = {j for steps in graph.values() for _, j in steps}
    assert set(dist) == set(product(destinations, phases))
    delta = {(p, d): [(8*env["earn"][env["shift"](p), q, d]-cost(q), q)
                      for q in phases] for p in phases for d in R}
    work = deque(dist)
    pending = set(work)
    while work:
        i, p = work.popleft()
        pending.remove((i, p))
        x = dist[i, p]
        for d, j in graph[i]:
            for e, q in delta[p, d]:
                k = j, q
                if x+e < dist[k]:
                    assert x+e >= -8*13
                    dist[k] = x+e
                    if k not in pending:
                        pending.add(k)
                        work.append(k)

    # Every start, transition and finish, independently of relaxation.
    for i, steps in graph.items():
        for d, j in steps:
            for p in phases:
                assert dist[j, p] <= reserve(i, d, p, True) - cost(p)
    slack = 10**6
    for (i, p), x in dist.items():
        for d, j in graph[i]:
            for e, q in delta[p, d]:
                assert dist[j, q] <= x+e
            slack = min(slack, x+reserve(i, d, p, False))
    assert slack == 5
    print("run potential states, minimum terminal slack in eighths", len(dist), slack)


def variants(at_p):
    for a, b, i in product(R, repeat=3):
        if at_p:
            yield ((1, a), (0, i), (2, b), (0, 5-i))
        else:
            yield ((0, i), (1, a), (0, 5-i), (2, b))


def power(turn, r):
    return turn[0], turn[1]*r % 5


@lru_cache(None)
def charge(p, q):
    h = depth(p, q)
    at_p = bool(p[0][0])
    if len(q) == 4:
        if at_p and h == 2:
            if p[0] == power(q[0], 2):
                return 3
            if p[2] == power(q[2], 2):
                return 9
            return 6
        return four["charge"](p, q)

    assert h <= 3
    a = int(at_p)
    t = q[a][1]*pow(p[a][1], -1, 5) % 5
    if h == 1 and t == 2:
        for r, value in [(2, 4), (3, 4), (4, 0)]:
            if q[1-a] == power(p[3-a], r):
                return 9-value if at_p else value
    if at_p:
        return 3 if h == 1 else 9
    if h == 3:
        assert t == 4
        return 18
    if h == 2:
        return {1: 9, 2: 6, 3: 12}[t]
    return 6


def junctions():
    send = set()
    for f, g, d in product(R, repeat=3):
        if (f+g+d) % 5:
            continue
        assert (-f-g) % 5  # depth two prevents length three

        def prices(x):
            t = (-d*pow(x, -1, 5)) % 5
            return [6, {2: 6, 3: 12, 4: 18}[t]]

        for ell in (1, 2):
            for a, b in product(prices(f), prices(g)):
                if a+b+3*ell <= 30:
                    continue
                assert min(a, b) > 6 and f != g
                if ell == 2:  # exactly one inverse, hence excluded by §1
                    continue
                send.add((ell, min(a, b), max(a, b), a+b+3*ell-30))
    assert send == {(1, 12, 18, 3)}
    assert 6+12+12 == 30
    # With a V face at P, f_2 and g_2 are inverse on a long arm.
    for d in R:
        assert d != -d % 5 and 2*d % 5 != -d % 5
    print("transfer (length, two charges, excess)", send)


def labels():
    def mat(w):
        a = b = c = 0
        for t in w:
            x, y = {"x": (1, 0), "X": (-1, 0), "y": (0, 1), "Y": (0, -1)}[t]
            a, b, c = (a+x) % 5, (b+y) % 5, (c+a*y) % 5
        return a, b, c

    def comm(x, y):
        return x+y+inv(x)+inv(y)

    def lift(w):
        return "".join((pads[t]*5+t+pads[t]*5) for t in w)

    def certificate(pieces):
        # Replace lifted letters in the actual word by their ordinary letters.
        lhs = prefix = ""
        roots = []
        for word, lifted in pieces:
            lhs += lift(word) if lifted else word
            for t in word:
                if lifted:
                    roots.append(prefix+pads[t]+inv(prefix))
                prefix += t
                if lifted:
                    roots.append(prefix+pads[t]+inv(prefix))
        assert free(lhs+inv(prefix)) == free("".join(w*5 for w in roots))
        return lhs, free(prefix)

    pads = {"x": "xxyyXXYY", "y": "XXYYxxyy"}
    pads.update({inv(t): inv(w) for t, w in list(pads.items())})
    positive = [(a, b) for a, b in product(range(5), repeat=2) if (a or b) in (1, 2)]
    assert len(positive) == 12 and all((-a % 5, -b % 5) not in positive for a, b in positive)
    j2 = "aabABABaBBabAbABababABBABaBabAABabbabAbbAB".translate(
        str.maketrans("abAB", "xyXY"))
    assert len(j2) == 42
    words = ["x"*a+"y"*b+"xyXY"*c for a, b, c in product(range(5), repeat=3)]
    assert len({mat(w) for w in words}) == 125
    count = 0
    for b, i in product(words+[j2], (1, 2)):
        a, t, c = mat(b)
        if a or t:
            r, k = next((r, k) for r, k in positive
                        if ((r-a) % 5, (k-t) % 5) in positive and (r*t-k*a) % 5)
        else:
            r = next(r for r in (1, 2) if (r*i-c) % 5)
            k = 0
        for z in ("", "xyXY", "xyXY"*2):
            u = z+"x"*r+"y"*k
            v = "Y"*i+inv(u)+b+"y"*i
            assert mat(u)[:2] in positive and mat(inv(v))[:2] in positive
            assert mat(comm(u, "y"*i)) == (0, 0, r*i % 5)
            assert all(mat(u*j) != mat(v) for j in R)
            _, target = certificate([(u, True), ("y"*i, False), (v, True), ("Y"*i, False)])
            assert target == free(b)
            count += 1
    print("verified lift products of fifth powers including J2", count)
    for i, u in product((1, 2, -1, -2), ("x", "xy", "y", "xyXY", j2)):
        y = "y"*i if i > 0 else "Y"*(-i)
        g = inv(y)
        lhs, target = certificate([(u, True), (y, False), (g+inv(u)+inv(g), True),
                                   (inv(y), False)])
        assert free(lhs) == free(comm(lift(u), y+inv(lift(y))))
        assert target == ""
    for i, j in product(R, repeat=2):
        assert (i, j, 5-i, 5-j) not in s["P"]
    print("discrepancy commutator certificates", 4*5)


runs()
four["contacts"](variants, charge)
junctions()
labels()
