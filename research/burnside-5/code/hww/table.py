# codex-8e3d, #173. Translate pp. 465–467 of Havas–Wall–Wamsley into F(a,u).
from pathlib import Path
import json
import re
import sys

source = Path(__file__).resolve().parent
if (source / "HWWData.lean").exists():  # standalone handoff
    source = source / "HWWData.lean"
else:
    source = source.parents[1] / "Burnside5/Core/HWWData.lean"
rows = {(int(j), int(i)): tuple(json.loads(t)) for j,i,t in
        re.findall(r'\(\((\d+),(\d+)\),(\[[,\d]*\])\)', source.read_text())}
assert len(rows) == 151 and all(1 <= i < j <= 34 for j, i in rows)
assert all(t and all(j < k <= 34 for k in t) for (j,i),t in rows.items())
pairs = [(j, i) for j in range(2, 35) for i in range(1, j)]
parents = {t[0]:(j,i) for (j,i),t in rows.items() if len(t) == 1}
assert sorted(parents) == list(range(3,35))

def inverse(w):
    return w[::-1].swapcase()

def comm(a,b):
    return inverse(a) + inverse(b) + a + b

def reduce_word(w):
    s = []
    for c in w:
        if s and s[-1] == c.swapcase():
            s.pop()
        else:
            s.append(c)
    return ''.join(s)

g = {1:'a', 2:'u'}
for k in range(3,35):
    j,i = parents[k]
    g[k] = reduce_word(comm(g[j],g[i]))

def rel(j,i):
    return reduce_word(comm(g[j],g[i]) + inverse(''.join(g[k] for k in rows.get((j,i),()))))

chain={1:'a',2:'u'}
for k in range(3,35):
    j,i=parents[k]
    assert i in (1,2)
    chain[k]=chain[j]+chain[i]

def expand(w):
    # Right adjoint of the left-normed Lie bracket on w.
    if len(w)==1:
        return {w:1}
    from collections import Counter
    z=Counter()
    for a,c in expand(w[:-1]).items():
        z[a+w[-1]]+=c
        z[w[-1]+a]-=c
    return {s:c for s,c in z.items() if c}

def deep(d):
    assert d>=13
    for j,i in pairs:
        if len(chain[j]+chain[i])>d:
            assert (j,i) not in rows
            yield (j,i),{chain[j]+w:c for w,c in expand(chain[i]).items()}

if __name__ == '__main__':
    if len(sys.argv) == 3:
        print(rel(*map(int,sys.argv[1:])))
    else:
        for j,i in pairs:
            t = rows.get((j,i), ())
            assert (rel(j,i) == '') == (len(t) == 1)
            print(j, i, len(t), *t)
        if len(sys.argv)==2:
            d=int(sys.argv[1])
            for w in sorted({s[:d] for _,e in deep(d) for s in e}):
                print(w)
