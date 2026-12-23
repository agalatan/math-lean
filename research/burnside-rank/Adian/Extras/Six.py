"""Shortest nonempty signed normal forms returning in the two finite actions."""
from pathlib import Path
import sys,json
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'Generators'))
from Generate import Sweep,inv
def main(repo):
    h=(repo/'research/burnside-infinity/positive/Checks/HWW.hpp').read_text()
    raw=h.split('R"hww(')[1].split(')hww"')[0]
    assert json.loads(raw)==json.loads((repo/'research/burnside-pentagon/hww.json').read_text())
    print('HWW tables agree.')
    t='yxyyXy'
    for m in (625,3125):
        r=Sweep(m)
        paths=[(0,'')]
        for ll in range(1,8):
            paths=[(r.walk(p,c)[0],w+c)for p,w in paths for c in 'xyXY'
                   if not (w.endswith(inv(c)) or w.endswith(c*2))]
            good=[w for p,w in paths if not p]
            assert sorted(good)==(sorted([t,inv(t)]) if ll==6 else [])
            print(m,ll,len(paths),len(good),*good)
    assert 'Y'+t+'y'=='YyxyyXyy'
    print('The conjugate after free reduction is xyyXyy, turn type 1242.')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions must be enabled')
    main(Path(sys.argv[1]))
