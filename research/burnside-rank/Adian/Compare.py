from pathlib import Path
import sys
a = Path('Direction.check').read_text().splitlines()[2:-1]
b = Path(sys.argv[1]).read_text().splitlines()[7:]
assert len(a)==len(b)==64
for j,(x,y) in enumerate(zip(a,b)):
    p,q=x.split(),y.split()
    assert p[:2]==q[:2]==[str(j),'rank']
    assert len(p)==len(q)==9
    assert [int(r) for r in p[3:]] == [2048 if int(r)==8192 else int(r) for r in q[3:]]
print('All 384 reduced pivot comparisons passed at degree twelve.')
