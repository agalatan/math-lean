#!/usr/bin/env python3
"""Replay in empty directories with the checkout supplying sources and Mathlib."""
import sys, os, re, subprocess, tempfile
from pathlib import Path
root = Path(__file__).resolve().parent
repo = Path(sys.argv[1]).resolve()
front = repo/'research/burnside-frontier/lean'
core = repo/'research/burnside-5'
libs = sorted((repo/'template/.lake/packages').glob('*/.lake/build/lib/lean'))
os.environ['ELAN_TOOLCHAIN'] = 'leanprover/lean4:v4.36.0'
os.chdir(root)

def build(name):
    if name in seen or name.startswith(('Mathlib', 'Lean.', 'Std.', 'Init.')):
        return
    base = core if name.startswith('Burnside5.') else root if name.startswith('Audit7.') else front
    location = name.replace('.', '/')
    src = base/(location+'.lean')
    text = src.read_text()
    for dependency in re.findall(r'^import (\S+)', text, re.M):
        build(dependency)
    print('Checking', name, flush=True)
    target = Path(out)/(location+'.olean')
    target.parent.mkdir(exist_ok=True,parents=True)
    cmd = ['lean','-j2','-s','131072','-DwarningAsError=true','--root='+str(base),'-o',str(target),str(src)]
    p = subprocess.run(cmd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    print(p.stdout,end='',flush=True)
    p.check_returncode()
    if base == root:
        assert not re.search(r'\b(sorry|axiom|admit|unsafe|implemented_by)\b', text), name
        assert text.count('native_decide') == (1 if name == 'Audit7.Native' else 0)
        reports = re.findall(r'depends on axioms: \[(.*?)\]',p.stdout,re.S)
        assert len(reports)==text.count('#print axioms')>0, name
        for line in reports:
            found={s.strip() for s in line.split(',')}-{'propext','Quot.sound','Classical.choice'}
            extras = set()
            if name=='Audit7.Native':
                extras={'checked._native.native_decide.ax_1_1','PC.rank_test._native.native_decide.ax_1_1'}
            if (name=='Audit7.Criterion' and line not in reports[:2]) or name=='Audit7.Fibres':
                extras={'PC.rank_test._native.native_decide.ax_1_1'}
            if name=='Audit7.Native' and line==reports[0]:
                extras={'checked._native.native_decide.ax_1_1'}
            assert found==extras, (name,found,extras)
    seen.add(name)

with tempfile.TemporaryDirectory() as out:
    os.environ['LEAN_PATH']=os.pathsep.join(map(str,[out,*libs]))
    subprocess.run(['lean','--version'],check=True)
    seen=set()
    modes={'star':['Audit7.Native','Audit7.Three'],'row':['Audit7.Criterion'],'fibres':['Audit7.Fibres'],'index':['Audit7.Exact'],'all':['Audit7.Native','Audit7.Criterion','Audit7.Exact','Audit7.Fibres']}
    for item in modes[sys.argv[2] if len(sys.argv)>2 else 'all']:
        build(item)
    print('Passed source replay and axiom checks for all local reports.',len(seen),'modules.')
