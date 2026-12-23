"""Replay the exterior tests for the five q-translates. Pass a math-lean checkout as argv[1]."""
from contextlib import redirect_stdout
from functools import lru_cache
from io import StringIO
from pathlib import Path
from runpy import run_path
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")
with redirect_stdout(StringIO()):
    joint = run_path(str(Path(sys.argv[1]) / "research/burnside-5/code/shear/adian-joint-turns.py"))
base = joint["s"]

def power(s, k):
    return s * k if k >= 0 else s[::-1].swapcase() * (-k)

def reduce(w):
    z = []
    for c in w:
        h = c.lower()
        i = 1 if h == c else -1
        if z and z[-1][0] == h:
            i += z.pop()[1]
        if i % 5:
            z.append((h, (i+2)%5 - 2))
    return "".join(power(h,i) for h,i in z)

def mark(i):
    C = "Xyx"
    return power(C,-i) + power("y",-i) + "xyX" + power("y",i-1) + power(C,i+1)

z,p,q,r = map(mark,range(4))
assert reduce("".join(mark(i) for i in range(5))) == reduce("xyXYY"*5)
for exponents in [(0,1,-1),(0,1,-1,2,-2)]:
    words = [p,r] + [power(q,-i) + z + power(q,i) for i in exponents]
    # Move the common base point one x-step to a two-color state.
    edges, vertices, turns = base["incidence"](base["joint"]([reduce("x"+w+"X") for w in words]))
    rank = len(edges)-vertices+1
    assert rank == len(words)
    @lru_cache(None)
    def run(i, k):
        nxt = turns[i, k % 2].get((1,1,4,4)[k])
        return 1 if nxt is None else 1 + run(nxt, (k+1)%4)
    unchanged = max(run(i,k) for i in edges for k in range(4))
    score = joint["score"](turns)
    assert unchanged <= 8 and score >= -54
    print(exponents, "edges", len(edges), "vertices", vertices, "rank", rank,
          "unchanged", unchanged, "score", score)

t = "yxyyXy"
for src, reps, expected in [(base["s"]["words"](), (0,1,-1,2), 20), (joint["words"], (0,1,-1), 51)]:
    words = [reduce(power(t,i)+w+power(t,-i)) for i in reps for w in src]
    folded = base["joint"](words)
    t_edge = 0
    for a in t:
        t_edge = folded[t_edge][a]
    edges, vertices, turns = base["incidence"](folded)
    assert t_edge in edges and t_edge != 0
    rank = len(edges)-vertices+1
    assert rank == expected
    run.cache_clear()
    unchanged = max(run(i,k) for i in edges for k in range(4))
    score = joint["score"](turns)
    assert unchanged <= 8 and score >= -54
    print("t conjugates", reps, "edges", len(edges), "vertices", vertices, "rank", rank,
          "unchanged", unchanged, "score", score)
