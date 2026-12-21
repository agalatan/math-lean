# research/burnside-factors/Controls.py
"""codex-2127. Check the original products and the marked inputs of Half.cpp."""
from pathlib import Path
import sys
from Corners import J1, J2, P21, P23

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / 'burnside-star/rank'))
from StarFamily import row, pentagon, cycle, inv, conj, rewrite


def product(roots):
    stack = []
    for r in roots:
        assert r and set(r) <= set('abAB')
        for c in r*5:
            if stack and c == stack[-1].swapcase():
                stack.pop()
            else:
                stack.append(c)
    return ''.join(stack)


def main():
    for path, count in [('burnside-5/data/Products.txt', 192),
                        ('burnside-5/code/descent/PentagonRoots.txt', 2)]:
        data = (ROOT / path).read_text().splitlines()
        assert len(data) == count
        for line in data:
            w, *roots = line.split()
            assert w == product(roots)
        print(path, count, 'free identities')
    roots = (ROOT / 'burnside-widths/data/J1.txt').read_text().splitlines()
    assert len(roots) == 23 and product(roots) == J1
    print('J1 checked with', len(roots), 'roots')
    paper = (ROOT / 'burnside-5/sources/Burnside-Pentagon.tex').read_text()
    assert all(len(s) == 47 and s in paper for s in [P21, P23]) and P21 != P23
    source = Path(__file__).with_name('Half.cpp').read_text()
    for params, text in [((1,1,1),'txwttxxwXttXXWW'), ((3,2,-1),'TTxxWtXWXXtxww'),
                         ((1,3,-1),'tXXWttxWxxttXww')]:
        v = row(*params)
        z = v[1] + v[2] + inv(v[1]) + v[3]
        assert rewrite(z) == text and f'parse("{text}")' in source
    assert pentagon(row(3,2,-1)) == conj(J2,'baBBabb')
    assert cycle(pentagon(row(1,3,-1))) == cycle(P21.swapcase())
    print('All three halves checked. The two 47-letter inputs are distinct.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
