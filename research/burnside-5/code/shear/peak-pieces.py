#!/usr/bin/env python3
"""S118. Check the two cutoffs on the pentagons. codex-8e3d, #591."""
from pathlib import Path
import runpy

here = Path(__file__).resolve().parent
data = runpy.run_path(str(here / "peak-overlap.py"))
tools = data["tools"]
check, plain, inv = (tools[k] for k in ("check", "plain", "inv"))


def cutoff(p, mode):
    return 3*p if mode == "cube" else 11*p//4 + 1


def hits(w, mode):
    for p in range(1, len(w)+1):
        m = cutoff(p, mode)
        if m > len(w):
            break
        for i in range(len(w)-m+1):
            if w[i:i+m-p] == w[i+p:i+m]:
                yield i, i+m, p


def allowed(s, mode):
    check(s and plain(s+s) == s+s)
    # First start below |s|, interval length at most 3|s|.
    return all(p >= len(s) for _, _, p in hits(s*4, mode))


def pieces(w, mode):
    n = 0
    while w:
        stop = min((j-1 for _, j, _ in hits(w, mode)), default=len(w))
        w = w[stop:]
        n += 1
    return n


def short_on_circle(s):
    n = len(s)
    if s in (s+s)[1:-1]:
        return False
    for i in range(n):
        w = (s+s)[i:i+n]
        for p in range(1, n):
            m = 5*p//2 + 1
            if m <= n and w[:m-p] == w[p:m]:
                return False
    return True


def neighbors(w):
    # All neighbors of length <= len(w), with arbitrary fifth powers.
    for p in range(1, 2*len(w)//5+1):
        m = (5*p+1)//2
        for i in range(len(w)-m+1):
            s = w[i:i+p]
            if (s*5)[:m] == w[i:i+m]:
                yield tools["turn"](w, i, s, 0)


example = "abaBabaBab"
check(short_on_circle(example))
check((example*2)[:11] == ("abaB"*3)[:11])
peak = "AbAbbAbAbbAbA"
tie = tools["turn"](peak, 4, "bA", 0)
check(tie == "AbAbaBaBabAbA" and tie < peak)
check(len(tools["turn"](peak, 0, "AbAbb", 0)) == 12)
check(set(neighbors(tie)) == {peak})

for mode in ("cube", "tight"):
    for s in ("AbAbb", "bA", example):
        check(allowed(s, mode))
    for w in (data["words"]["J1"], data["words"]["J2"], data["peak"]):
        check(pieces(w, mode) == 1)
    w = data["words"]["J1"]
    path = [w]
    for i, s in data["steps"]:
        check(allowed(s, mode))
        w = tools["turn"](w, i, s, 2)
        path.append(w)
    check(not w and len(path) == 26 and max(map(len, path)) == 50)
    check(max(pieces(w, mode) for w in path) == 3)
    print(mode, "J1 and J2 good, J1 peak 50 with at most three pieces")


# S119. A code is a signed letter and a rotated signed copy of J1.
letters = "abAB"
indices = [195, 575, 209, 246, 505, 1, 505, 55,
           9, 419, 342, 220, 370, 347, 352, 0]
copies = []
for a in letters:
    for b in letters:
        if a.lower() == b.lower():
            continue
        table = str.maketrans(letters, a + b + inv(a) + inv(b))
        transformed = [w.translate(table) for w in path]
        for chain in (transformed, list(map(inv, transformed))):
            for k in range(42):
                copies.append((chain, k))

codes, lengths, widths = [], [], []
for i, index in enumerate(indices):
    letter = letters[i % 4]
    chain, k = copies[index]
    g = inv(chain[0][:k]) if k <= 21 else chain[0][k:]

    def adjoin(w):
        return w + letter if i % 2 else letter + w

    code = adjoin(chain[0][k:] + chain[0][:k])
    local = [plain(adjoin(g + v + inv(g))) for v in chain]
    check(local[0] == code and local[-1] == letter)
    check(len(code) == 43 and len(local) == 26)
    lengths.extend(map(len, local))
    widths.extend(pieces(w, "tight") for w in local)
    codes.append(code)

check(len(set(codes)) == 16)
offset = {}
for i, x in enumerate(codes):
    check(all(x[:-p] != x[p:] for p in range(1, 24)))
    for j, y in enumerate(codes):
        if i//4 == j//4:
            continue
        w = x+y
        check(plain(w) == w)
        check(all(p >= 24 for _, _, p in hits(w, "tight")))
        check(all(x[k:k+38] != y[k:k+38] for k in range(6)))
        for k in range(43):
            check(offset.setdefault(w[k:k+43], k) == k)
check((len(offset), max(lengths), max(widths)) == (6938, 83, 4))
print(len(codes), "codes,", len(offset), "synchronized factors,",
      len(lengths), "local words, max length", max(lengths), "width", max(widths))
