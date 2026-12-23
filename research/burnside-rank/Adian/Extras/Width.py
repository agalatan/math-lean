"""Replay S147 and verify the additional endpoint arithmetic. Python 3."""
from pathlib import Path
from fractions import Fraction as Q
import sys
import runpy
import contextlib
import io
assert __debug__
with contextlib.redirect_stdout(io.StringIO()):
    s = runpy.run_path(str(Path(sys.argv[1])/'research/burnside-5/code/shear/adian-joint-turns.py'))
print("S147 replay passed")
c = (1,1,4,4)
assert s["canonical"]((1,2,4,2)) not in s["missing"]
assert s["canonical"](c) in s["missing"] and len(s["missing"]) == 44
def readings(z):
    a,b,c,d=z
    return {(a,b,c,d),(c,d,a,b),(5-a,5-d,5-c,5-b),(5-c,5-b,5-a,5-d)}
assert len(readings(c))==4
assert all(readings(z).isdisjoint(readings(c)) for z in s["missing"] if z!=s["canonical"](c))
assert {z for z in s["missing"] if z!=s["canonical"](c)}.__len__()==43
print("c orientations and 43 remaining test axes passed")
L=Q(16,100)+Q(10,100*100)
P=3*Q(16,100)+Q(30,100)
assert max(2*L,L+P,Q(24,100)) <= 1
assert Q(3,100)<=Q(1,8) and 2*13>=25
assert 20*Q(400,100)>60 and 20*3==60
assert 60-50-2==8
print("arc bounds L",L,"early P",P,"sum",L+P,"Euler gain",60-50-2)
# Modified L-L bound for d>=1,M>=100. Use 1+1/d<=2 and 1/M<=1/100.
assert 2*(8+Q(1,100))+Q(2,100)<=20
assert Q(20,100)*2<1 and 20+5*3<=2*20
assert 1500//5==300 and 8+300-60>0
print("d-window constants passed")
