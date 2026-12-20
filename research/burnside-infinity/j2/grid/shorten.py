"""Remove cancellation components missing the target. Recheck literal equality."""
from pathlib import Path
from shape import inverse, reduce

def shrink(roots, target):
    # All five copies of one root share position numbers. Build a disjoint
    # set over root and target positions. Every free cancellation equates two.
    size = sum(map(len, roots))
    parent = list(range(size+len(target)))
    def find(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    stack = []
    base = 0
    for word in roots+[inverse(target)]:
        for _ in range(5 if base < size else 1):
            for j, c in enumerate(word):
                if stack and stack[-1][0].swapcase() == c:
                    _, k = stack.pop()
                    parent[find(k)] = find(base+j)
                else:
                    stack.append((c,base+j))
        base += len(word)
    assert not stack
    keep = {find(i) for i in range(size,base)}
    result = []
    base = 0
    for word in roots:
        t = reduce(''.join(c for j,c in enumerate(word) if find(base+j) in keep))
        if t:
            result.append(t)
        base += len(word)
    return result

def verify(roots, target):
    assert reduce(''.join(u*5 for u in roots)) == target
    return len(roots), sum(map(len,roots)), max(map(len,roots))

if __name__ == '__main__':
    here = Path(__file__).parent
    for i, line in enumerate((here/'../../../burnside-5/code/descent/PentagonRoots.txt').read_text().splitlines()):
        word, *old = line.split()
        new = shrink(old,word)
        for _ in range(3):
            new = shrink(new,word)
        print(word,verify(old,word),verify(new,word))
        cert = (here/f'cert{i}.txt').read_text().split()
        assert [word]+new == cert
