"""codex-2f29. Read the output of the S41 verifier. Emit the norm words."""
import json
import sys
from pathlib import Path


def inv(w):
    return w[::-1].swapcase()


def red(w):
    stack = []
    for letter in w:
        a, power = letter.lower(), 1 if letter.islower() else -1
        if stack and stack[-1][0] == a:
            power += stack.pop()[1]
        power = (power + 2) % 5 - 2
        if power:
            stack.append((a, power))
    return ''.join((a if n > 0 else a.upper()) * abs(n) for a, n in stack)


def power(w, n):
    return w*n if n >= 0 else inv(w)*(-n)


def by(w, a):
    return red(a + w + inv(a))


def main():
    pairs, = [json.loads(s) for s in sys.stdin if s.startswith('[[')]
    assert len(pairs) == 1311
    assert all(set(w+h) <= set('xy') for h,w in pairs)
    roots = {red(inv(w)+h+w) for h,w in pairs}
    raw = set()
    for j in range(-2,3):
        prefix = power('y',j)
        raw.add(by('x',prefix))
        for c in roots:
            raw.update([by(c,prefix+'X'),by(c,prefix)])
    assert len(raw) == 6646
    def rep(w):
        return min([red(power(w,j)) for j in [1,-1,2,-2]], key=lambda a:(len(a),a))
    words = sorted({rep(w) for w in raw}, key=lambda a:(len(a),a))
    assert len(words) == 6051 and words[0] and len(words[-1]) == 29
    table = ''.join(w+'\n' for w in words)
    path = Path(__file__).with_name('NormWords.txt')
    if '--write' in sys.argv:
        path.write_text(table)
    else:
        assert path.read_text() == table
    print(len(raw),'reduced words,',len(words),'representatives, length at most',len(words[-1]))


if __name__ == '__main__':
    main()
