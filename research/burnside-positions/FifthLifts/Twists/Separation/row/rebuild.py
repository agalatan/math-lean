"""codex-2f29. Rebuild and compare the text certificates with C++17 and Python 3."""
if not __debug__:
    raise RuntimeError("Run without -O")
from check import W, E, D, X, code, test, twist, fifths, expand, mul, addto
from pathlib import Path
from itertools import product
from textwrap import fill
import subprocess, tempfile
def put(f,r):
    print(len(r),*(code(w)*5+c for w,c in r.items()),file=f)
def gen(k,target):
   f=open(target,'w')
   for r in [twist(k,i) for i in X]+list(fifths()):
      if not r:continue
      d=min(map(len,r))
      for t in range(D-d,-1,-1):
        for v in product(X,repeat=t):
          for j in range(t+1):
             put(f,{v[:j]+w+v[j:]:c for w,c in r.items() if len(w)<=D-t})
   print(0,file=f)
   for i in X:
      a=expand(W,i)
      for j in X:
          b=expand(E,j)
          put(f,addto(mul(a,b),mul(b,a),-1))
   f.close()

if __name__=="__main__":
    root=Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/"elim"
        target=Path(tmp)/"matrix"
        subprocess.run(["c++","-O3","-std=c++17",str(root/"elim.cpp"),"-o",str(exe)],check=True)
        for k in (2,-2):
            gen(k,target)
            with open(target,"rb") as f:
                out=subprocess.check_output([str(exe)],stdin=f)
            z=out.decode("ascii").splitlines()[:5]
            assert len(z)==5 and all(len(line)==19531 for line in z)
            expected="\n\n".join(fill(line,width=100) for line in z)+"\n"
            assert (root/f"row{k}.txt").read_text()==expected
            test(k)
