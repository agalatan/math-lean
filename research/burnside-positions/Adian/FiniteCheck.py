"""Cross-check MorseTable.lean using ordered exponent vectors instead of a rewriting stack.

Run with a math-lean checkout as argument. This is a second calculation, not part of
the trusted Lean proof. Only equality of the collected words is used. Inequality
of vectors would not, on its own, be a proof of inequality in a group.
"""
import json, sys
from pathlib import Path


def check(ok):
    if not ok:
        raise AssertionError("finite table check failed")


rows = {tuple(pair): w for pair,w in json.loads(
    (Path(sys.argv[1]) / 'research/burnside-pentagon/hww.json').read_text())}
check(rows[2,1] == [3])
check(all(1 <= i < j <= 34 and i <= 10 and all(j < k <= 34 for k in r)
          for (j,i),r in rows.items()))


def append(v,i):
    v[i] = (v[i]+1) % 5
    if i > 10:
        return
    suffix = v[i+1:]
    v[i+1:] = [0]*len(suffix)
    for j,c in enumerate(suffix,i+1):
        if not c:
            continue
        # g_i^{-1} g_j g_i = g_j [g_j,g_i].
        unit = [j]+rows.get((j,i),[])
        if j > 10:
            for k in unit:
                v[k] = (v[k]+c)%5
        else:
            for _ in range(c):
                for k in unit:
                    append(v,k)


def product(x,y):
    v = x.copy()
    for i,c in enumerate(y):
        for _ in range(c):
            append(v,i)
    return v


def letters(w):
    v = [0]*35
    for i in w:
        append(v,i)
    return v


a,b = letters([1]),letters([1,3,3,3,3])
for n in range(1,6):
    print("Stage",n,"matching vector",a == b)
    if n < 5:
        a,b = product(a,b),product(b,a)
check(a == b)
w = "abbab"
for i in range(5):
    w = "".join("ab" if c == "a" else "ba" for c in w)
check(len(w) == 160)
for p in range(1,81):
    for i in range(len(w)-2*p):
        check(w[i:i+p+1] != w[i+p:i+2*p+1])
print("Length 160, no overlaps")
print(w)
