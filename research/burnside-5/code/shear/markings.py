# codex-8e3d. Verify the two markings in notes/MIRROR.md with Python 3.
from pathlib import Path
import json

if not __debug__:
    raise SystemExit("Run without -O so the checks are enabled")

rows = {(j, i): r for (j, i), r in
        json.loads((Path(__file__).resolve().parents[3] / "burnside-pentagon/hww.json").read_text())}
assert all(1 <= i < j <= 34 and i <= 10 and all(j < k <= 34 for k in r)
           for (j, i), r in rows.items())

# Right multiplication by g_i. Conjugate the old suffix by g_i.
# Recursion increases i. The subgroup on indices 11 through 34 is abelian.
def append(v, i):
    v[i] = (v[i] + 1) % 5
    if i > 10:
        return
    old = v[:]
    v[i+1:] = [0] * (34 - i)
    for j in range(i + 1, 35):
        if not old[j]:
            continue
        block = [j] + rows.get((j, i), [])
        if j > 10:
            for k in block:
                v[k] = (v[k] + old[j]) % 5
        else:
            for _ in range(old[j]):
                for k in block:
                    append(v, k)

def collect(word):
    v = [0] * 35
    for ch in word:
        for _ in range(4 if ch.isupper() else 1):
            append(v, 1 if ch.lower() == 'a' else 2)
    return {i: n for i, n in enumerate(v) if n}

def inv(w):
    return w[::-1].swapcase()

def conj(w, g):
    return inv(g) + w + g

def comm(w, g):
    return inv(w) + conj(w, g)

def free(word):
    s = []
    for c in word:
        if s and s[-1] == inv(c):
            s.pop()
        else:
            s.append(c)
    return ''.join(s)

a, b = 'a', 'b'
for t in (conj(a, b), b):
    c = conj(a, t)
    d = conj(a, c)
    z = conj(a, d * 2)
    q, h = c * 2, t * 2
    X, Y = z + conj(a, q), a + conj(z, q)
    V, W = inv(Y) + X, inv(Y) + h
    test = collect(free(comm(V, W)))
    if t == b:
        assert {k: v for k, v in test.items() if k <= 16} == {15: 2, 16: 1}
    else:
        U = b
        for _ in range(5):
            U = free(comm(U, a))
        assert not test and collect(free(V)) == {23: 1, 29: 2, 32: 1}
        assert collect(U) == {23: 2, 29: 4, 32: 2}
        assert collect(free(V + U * 2)) == {}
        assert len(free(X + conj(Y, h) + inv(Y + conj(X, h)))) == 148
print("Both marked evaluations passed.")
