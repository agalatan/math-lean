"""Finite witness against the rank-one kernel bijection for two threshold choices.

Uppercase denotes inverse. Intervals are zero-based, end excluded.
The exposition in ChapterI.md justifies the reduction to this finite test.
"""
from functools import lru_cache


def inv(word):
    return word.swapcase()[::-1]


def reduced(word):
    return all(x.swapcase() != y for x, y in zip(word, word[1:]))


@lru_cache(maxsize=16384)
def elementary(period, p):
    assert p in (2, 3)
    d = len(period)
    if not reduced(period * 2):
        return False
    if p == 2:
        return len(set(period)) == d
    # A proper power is already disqualified by a shorter overlap.
    w = period * 3
    return all(w[i:i+h+1] != w[i+h:i+2*h+1]
               for h in range(1, d) for i in range(d))


def maximal(word, p):
    assert reduced(word)
    for d in range(1, (len(word)-1)//(p-1) + 1):
        for i in range(len(word)-(p-1)*d):
            j = i + (p-1)*d + 1
            if (i and word[i-1] == word[i+d-1]) or word[i:j-d] != word[i+d:j]:
                continue
            root = word[i:i+d]
            if not elementary(root, p):
                continue
            while j < len(word) and word[j] == word[j-d]:
                j += 1
            yield i, j, root


def reverse(word, interval, p):
    i, j, root = interval
    rest = (root*5)[j-i:]
    if len(rest) <= (p-1)*len(root):
        return None
    target = word[:i] + inv(rest) + word[j:]
    if not reduced(target) or (i, i+len(rest), inv(root)) not in maximal(target, p):
        return None
    return target


def witness(word, p, verbose=False):
    runs = list(maximal(word, p))
    if len(runs) != 2:
        return False
    runs.sort()
    (i, j, a), (k, l, b) = runs
    # Each maximal interval requires the other to be active, but neither
    # retains enough letters to meet the threshold outside the intersection.
    if not (i == 0 < k < j < l == len(word)):
        return False
    if k-i > (p-1)*len(a) or l-j > (p-1)*len(b):
        return False
    ends = []
    for r in runs:
        v = reverse(word, r, p)
        if v is None:
            return False
        back = list(maximal(v, p))
        if len(back) != 1 or reverse(v, back[0], p) != word:
            return False
        ends.append((v,back[0]))
    if verbose:
        print(f'p = {p}, X = {word}, maximal intervals {runs}')
        print(f'  Neighbors with their unique maximal intervals {ends}')
    return True


def arshon(stage):
    w = '1'
    for _ in range(stage-1):
        w = ''.join(('123','231','312')[int(x)-1][::(-1)**(j%2)]
                    for j, x in enumerate(w))
    return ''.join(('ab', 'aba', 'abba')[int(x)-1] for x in w)


def avoid_witnesses(length):
    """Cube-free binary words avoiding aaba, its dual, and both reverses."""
    words = ['']
    for _ in range(length):
        words = [w for v in words for c in 'ab' if
                 not (w := v+c).endswith(('aaba', 'bbab', 'abaa', 'babb'))
                 and not any(w.endswith(w[-d:]*3)
                             for d in range(1, len(w)//3+1))]
    return words


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    seq = arshon(4)
    for p, word, position in [(2, 'aaba', 9), (3, 'aabaababa', 67)]:
        assert seq.index(word) + 1 == position
        assert witness(word, p, True)
    for word in ('bbab', 'abaa', 'babb'):
        assert witness(word, 2)
    assert 'aabbaabbaab' in avoid_witnesses(11)
    assert not avoid_witnesses(12)
    print('Both positions in ν(A₄) and the sharp length bound 12 verified.')
