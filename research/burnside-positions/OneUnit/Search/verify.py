"""codex-2f29. Check logs locally. Optional full rerun uses 6 workers and several GB."""
import sys, subprocess, os
from pathlib import Path
from tempfile import TemporaryDirectory
from collections import Counter
from engel import D, sh, inv, red, comm

here=Path(__file__).resolve().parent
repo=Path(sys.argv[1]).resolve()

def check(test, why):
    if not test: raise RuntimeError(why)
def canon(s):
    def generate():
        for w in (s,s[::-1]):
            for i,ch in enumerate(w):
                q=sh(w[i:]+w[:i],97-ord(ch.lower()))
                yield q if q[0]=='A' else q.swapcase()
    return min(generate(),default='')
def shortening(fields,cap):
    _,n,result,_,w,_,pos,_,size,_,root,_,d=fields
    pos,size,d=map(int,(pos,size,d))
    relation=''.join(sh(root,d*j) for j in range(5))
    a=w[pos:]+w[:pos]
    check(a[:size]==relation[:size] and size<=min(len(a),len(relation)), 'prefix')
    r=inv(relation[size:])+a[size:]
    check(len(r)<=cap and len(w)<=cap, 'peak')
    check(canon(red(r,True))==result and len(result)==int(n),'shortening')

def readlog(path):
    events=[]
    expected=None
    for line in path.read_text().splitlines():
        p=line.split()
        if p[0] in ('input','deeper'):
            check(expected is None,'uncompleted case')
            expected=p[1]
        elif p[0]=='start':
            w=p[1]; cap=int(p[5])
            check(w==canon(w) and (expected is None or expected==w),'start')
            check(len(w)==int(p[3]),'length')
            expected=w
        elif p[0]=='shorter':
            shortening(p,cap)
            check(int(p[1])<len(expected),'strict descent')
            expected=p[2]
        elif p[0]=='COMPLETE':
            check(p[2]==str(len(expected)) and p[4]==p[6],'unfinished')
            check(sum(int(t.split('=')[1]) for t in p[7:])==int(p[4]),'visit count')
            events.append((expected,cap,int(p[4])))
            expected=None
        elif p[0]!='terminals':
            raise ValueError(line)
    check(expected is None, 'incomplete log')
    return events

data=subprocess.check_output(['node',str(here/'fibres.mjs'),str(repo)])
cases=subprocess.check_output([sys.executable,'-B',str(here/'fibres.py')],input=data)
check(cases==(here/'cases.txt').read_bytes(),'marked model')
print(cases.decode().splitlines()[0])
e=readlog(here/'descent.txt')
check(len(e)==49 and len({w for w,_,_ in e[:40]})==12,'case counts')
check(Counter(len(w) for w,_,_ in e[:40])=={24:8,28:24,40:8},'lengths')
check({w for w,_,_ in e[40:]}=={w for w,_,_ in e[:40] if len(w)<=28},'second pass')
check([s.split()[1] for s in (here/'descent.txt').read_text().splitlines() if s.startswith('input ')] ==
    [s.split()[1] for s in cases.decode().splitlines()[1:]],'inputs')
u=D(D("a"))
t=sh(u)
v=red(comm(comm(u,t),u),True)
z=readlog(here/'height10-1.txt')
check(z==[(canon(v),34,5236083)],'independent target')
print('40 cases, 12 terminal words. Verified every logged local shortening and count.')
print('Independent commutator',v,z)
q=readlog(here/'terminal.txt')
check({w for w,_,_ in q}=={w for w,_,_ in e[:40] if len(w)!=28},'third pass')
print('Terminal runs',[(len(w),cap,n) for w,cap,n in q])
check(subprocess.check_output([sys.executable,'-B',str(here/'marking.py')])==(here/'marking.txt').read_bytes(),'marking replay')
print('Marking replay matched.')
if '--full' in sys.argv:
    env=dict(os.environ)
    env.pop('DESCEND',None)
    with TemporaryDirectory() as td:
        def run(*cmd):
            return subprocess.check_output(cmd,cwd=td,env=env)
        run('c++','-std=c++17','-O3',str(here/'search.cpp'),'-o','search')
        Path(td,'cases.txt').write_bytes(cases)
        check(run('./search',v,'10','20000000')==(here/'height10-1.txt').read_bytes(),'height 10')
        result=run(sys.executable,str(here/'descend.py'))
        check(result==(here/'descent.txt').read_bytes(),'descent replay')
        Path(td,'descent.txt').write_bytes(result)
        check(run('bash',str(here/'terminal.sh'))==(here/'terminal.txt').read_bytes(),'terminal replay')
    print('Full C++ search replay matched.')
