#!/usr/bin/env python3
"""claude-7c94, task #552. Check a certificate printed by beam/beam.cpp against a word given separately.

    ./beam --word <w> ... | python3 verify_certificate.py <w>

The input must contain exactly one line "Start (len n): <word>" and then lines
"Turn i: rot=<r>, mult by (<s>)^-5 -> len <m>" with i = 1, 2, ... in order. The check:

  * the Start word is the cyclic reduction of <w>, up to rotation;
  * at each turn 0 <= r < length of the current word; the word is rotated by r letters, multiplied on the
    left by the inverse of s five times, reduced freely and cyclically, and replaced by its least rotation
    in the order a < b < A < B (the program's normal form: the next r is counted from it);
  * every stated length matches, and the last word is empty.

Then <w> is a product of conjugates of fifth powers in the free group on a, b, so it is 1 in every group
of exponent five.

With --mirror the input holds two paths from <w> (sections MIRROR PATH 1 and MIRROR PATH 2, as beam.cpp prints
on a mirror hit); see check_mirror for what is checked and why it proves <w> = 1 in B(2,5). Every failure exits with status 1 and a message; no check is an `assert`.
The functions are importable (census/quick_pass.py uses `check`)."""
import re
import sys

ORDER = {c: i for i, c in enumerate("abAB")}
START = re.compile(r"Start \(len (\d+)\): ([abAB]*)\s*$")
TURN = re.compile(r"\s*Turn (\d+): rot=(\d+), mult by \(([abAB]+)\)\^-5 -> len (\d+)")


def inv(w):
    return w[::-1].swapcase()


def cyc(w):
    st = []
    for c in w:
        if st and st[-1] == c.swapcase():
            st.pop()
        else:
            st.append(c)
    i, j = 0, len(st)
    while j - i >= 2 and st[i] == st[j - 1].swapcase():
        i += 1
        j -= 1
    return "".join(st[i:j])


def least(w):
    return min((w[i:] + w[:i] for i in range(len(w))), key=lambda u: [ORDER[c] for c in u]) if w else w


def replay(target, text):
    """Replay one certificate. Return (True, number of turns, last word) or (False, reason, None)."""
    if not target or set(target) - set("abAB"):
        return False, "the target must be a nonempty word in a, b, A, B", None
    want = least(cyc(target))
    lines = text.splitlines()
    starts = [m for m in map(START.match, lines) if m]
    if len(starts) != 1:
        return False, f"{len(starts)} Start lines, need exactly one", None
    cur = starts[0].group(2)
    if len(cur) != int(starts[0].group(1)):
        return False, "the Start line states a wrong length", None
    if cyc(cur) != cur or least(cur) != want:
        return False, "the Start word is not the cyclic reduction of the target, up to rotation", None
    cur = least(cur)
    turns = 0
    seen_start = False
    for line in lines:
        if START.match(line):
            seen_start = True
            continue
        if "Turn" not in line:
            continue
        m = TURN.match(line)
        if not m or not seen_start:
            return False, f"unreadable or misplaced turn line: {line.strip()[:60]}", None
        i, r, s, n = int(m.group(1)), int(m.group(2)), m.group(3), int(m.group(4))
        if i != turns + 1:
            return False, f"turn {i} follows turn {turns}", None
        if not cur or r >= len(cur):
            return False, f"turn {i}: offset {r} outside a word of {len(cur)} letters", None
        cur = least(cyc(inv(s) * 5 + cur[r:] + cur[:r]))
        if len(cur) != n:
            return False, f"turn {i}: length {len(cur)}, the certificate says {n}", None
        turns += 1
    return True, turns, cur


def check(target, text):
    """Return (True, number of turns) if the certificate ends at the empty word, else (False, reason)."""
    ok, info, end = replay(target, text)
    if not ok:
        return False, info
    if end != "":
        return False, f"the replay ends at a word of {len(end)} letters"
    return True, info


def check_mirror(target, text):
    """Two paths from the target, after the lines MIRROR PATH 1 and MIRROR PATH 2. Accept if exchanging b and B
    sends the target to a rotation of its inverse AND sends the end of path 1 to a rotation of the end of path 2.
    Then target ~ end1, target ~ end2 = swap(end1) ~ swap(target) ~ target^-1 modulo fifth powers (the swap is an
    automorphism), so the target is conjugate to its inverse in B(2,5), hence trivial (odd exponent)."""
    swap = str.maketrans("bB", "Bb")
    if least(cyc(target.translate(swap))) != least(cyc(inv(target))):
        return False, "exchanging b and B does not send the target to a rotation of its inverse"
    labels = re.findall(r"^MIRROR PATH (\S+)\s*$", text, flags=re.M)
    if labels != ["1", "2"]:
        return False, "need exactly the two sections MIRROR PATH 1 and MIRROR PATH 2, in that order"
    parts = re.split(r"^MIRROR PATH \S+\s*$", text, flags=re.M)
    ends = []
    for part in parts[1:]:
        ok, info, end = replay(target, part)
        if not ok:
            return False, info
        ends.append(end)
    if least(ends[0].translate(swap)) != ends[1]:
        return False, "the two end words are not mirror images up to rotation"
    return True, 0


if __name__ == "__main__":
    args = [a for a in sys.argv[1:] if a != "--mirror"]
    if len(args) != 1:
        sys.exit("usage: verify_certificate.py [--mirror] <target word> < certificate")
    if "--mirror" in sys.argv:
        ok, info = check_mirror(args[0], sys.stdin.read())
        if not ok:
            sys.exit(f"REJECTED: {info}")
        print(f"ACCEPTED: {args[0]} is conjugate to its inverse modulo fifth powers, hence 1 in B(2,5)")
        sys.exit(0)
    ok, info = check(args[0], sys.stdin.read())
    if not ok:
        sys.exit(f"REJECTED: {info}")
    print(f"ACCEPTED: {sys.argv[1]} is a product of {info} conjugates of fifth powers")
