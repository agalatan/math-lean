"""Verify a chain of cyclic words in which each word differs from the next by one conjugate of a fifth power.

usage: verify_chain.py <file> <maximal root length>
The file has one word per line; an empty line is the empty word.  For each consecutive pair (u, v) the script
looks for rotations u', v' such that the free cyclic reduction of u' v'^-1 is r^5 or r^-5 with r of at most the
given length.  If every step passes, the first word is a product of conjugates of fifth powers of the roots
printed (so it is 1 in G_L for L = the largest root length), by free reduction only."""
import sys


def red(w):
    s = []
    for ch in w:
        if s and s[-1] == ch.swapcase():
            s.pop()
        else:
            s.append(ch)
    return ''.join(s)


def cred(w):
    w = red(w)
    while len(w) > 1 and w[0] == w[-1].swapcase():
        w = w[1:-1]
    return w


inv = lambda w: w[::-1].swapcase()
words = [l.strip() for l in open(sys.argv[1]).read().split('\n')]
while len(words) > 1 and words[-1] == '' and words[-2] == '':
    words.pop()
maxlen = int(sys.argv[2]); used = []
for u, v in zip(words, words[1:]):
    found = None
    for i in range(max(1, len(u))):
        ur = u[i:] + u[:i]
        for j in range(max(1, len(v))):
            vr = v[j:] + v[:j]
            x = cred(ur + inv(vr))
            n = len(x)
            if n and n % 5 == 0 and n // 5 <= maxlen and x == x[:n // 5] * 5:
                found = x[:n // 5]
                break
        if found:
            break
    assert found, 'step fails: %s -> %s' % (u, v)
    used.append(found)
assert words[-1] == ''
print('chain of %d steps verified; root lengths: %s' % (len(used), sorted(len(r) for r in used)))
print('roots:', ' '.join(used))
