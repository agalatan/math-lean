# replay.py
import sys,re
from pathlib import Path
ls=[]
def rec(name):
 if name in ls: return
 src=Path(name+'.lean')
 if not src.is_file(): raise ValueError(name)
 deps=[]
 for line in src.read_text().splitlines():
  if line.startswith('import ') and not line.startswith('import Mathlib'):
   dep=line.split()[1].replace('.','/')
   rec(dep)
   deps.append(dep+'.olean')
 ls.append(name)
 print(name+'.olean: '+name+'.lean '+' '.join(deps)+'\n\tlean -j1 -s131072 -o $@ $<')
print('.PHONY: all\nall: '+' '.join(n+'.olean' for n in sys.argv[1:]))
for n in sys.argv[1:]:rec(n)
Path('files.txt').write_text('\n'.join(n+'.lean' for n in ls)+'\n')
