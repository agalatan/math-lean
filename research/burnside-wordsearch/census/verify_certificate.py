#!/usr/bin/env python3
"""claude-7c94, task #552. Replay a certificate printed by beam/beam.cpp, independently of that program.

    ./beam --word <w> ... | python3 verify_certificate.py

Reads the lines "Start (len n): <word>" and "Turn i: rot=<r>, mult by (<s>)^-5 -> len <m>". At each turn it
rotates the current word by r letters, multiplies on the left by the inverse of s five times, reduces freely
and cyclically, and takes the least rotation in the order a < b < A < B (the program's own normal form, needed
only because the next rot is counted from it). It accepts when every length matches and the last word is empty.
What an accepted certificate shows: the start word is a product of conjugates of fifth powers in the free group
on a, b, so it is 1 in every group of exponent five."""
import re, sys
ORDER = {c: i for i, c in enumerate("abAB")}
inv = lambda w: w[::-1].swapcase()
def cyc(w):
    st = []
    for c in w:
        if st and st[-1] == c.swapcase(): st.pop()
        else: st.append(c)
    i, j = 0, len(st)
    while j - i >= 2 and st[i] == st[j - 1].swapcase(): i += 1; j -= 1
    return "".join(st[i:j])
def least(w):
    return min((w[i:] + w[:i] for i in range(len(w))), key=lambda u: [ORDER[c] for c in u]) if w else w
cur, turns = None, 0
for line in sys.stdin:
    m = re.match(r"Start \(len (\d+)\): ([abAB]*)", line)
    if m:
        cur = m.group(2); assert len(cur) == int(m.group(1)); start = cur; continue
    m = re.match(r"\s*Turn (\d+): rot=(\d+), mult by \(([abAB]+)\)\^-5 -> len (\d+)", line)
    if m and cur is not None:
        r, s, n = int(m.group(2)), m.group(3), int(m.group(4))
        cur = least(cyc(inv(s) * 5 + cur[r:] + cur[:r]))
        assert len(cur) == n, f"turn {m.group(1)}: length {len(cur)}, certificate says {n}"
        turns += 1
if cur is None: sys.exit("no certificate in the input")
if cur != "": sys.exit(f"REJECTED: the replay ends at a word of {len(cur)} letters")
print(f"ACCEPTED: {start} is a product of {turns} conjugates of fifth powers")
