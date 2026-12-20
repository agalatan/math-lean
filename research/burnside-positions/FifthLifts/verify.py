"""Replay the off-CI modules with Lean 4.36.0 and audit every public theorem."""
import os, re, subprocess, sys
from pathlib import Path
from tempfile import TemporaryDirectory
here = Path(__file__).resolve().parent
repo = Path(sys.argv[1]).resolve()
core = repo/'research/burnside-5'
mods = 'PowerTrace Bound CentralPowers Exact Collect Nineteen Link Marker Lamp ReadFiber Relations LampCenter UniversalCenter Elementary Block TwistRow SplitBlock Forward Patterns'.split()
standard = {'propext','Quot.sound','Classical.choice'}
approved = {x + '._native.native_decide.ax_1_1' for x in ('Axis.passA','Axis.passB','PC.rank_test')}
approved |= {'Burnside5.Burnside.' + a for a in approved}
def source(m):
    if m == 'TwistRow': return repo/'research/burnside-positions/TwistRow.lean'
    return (here.parent/'Fifth' if m in mods[:3] else here)/(m+'.lean')
targets = sorted({m for f in map(source,mods) for m in
        re.findall(r'^import (\S+)',f.read_text(),re.M) if m not in mods})
if '--env' not in sys.argv:
    subprocess.run(['lake','build','--wfail',*targets],cwd=core,check=True)
    subprocess.run(['lake','env',sys.executable,str(here/'verify.py'),str(repo),'--env'],cwd=core,check=True)
    raise SystemExit
def need(test, why):
    if not test: raise RuntimeError(why)
def run(cmd,env=None):
    p=subprocess.run(cmd,cwd=core,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    if p.returncode:
        print(p.stdout,flush=True)
        p.check_returncode()
    return p.stdout
ver=run([os.getenv('LEAN_EXE','lean'),'--version']).strip()
need('version 4.36.0' in ver,ver)
print(ver,flush=True)
need({p.stem for p in here.glob('*.lean')}==set(mods[3:])-{'TwistRow'},'module list')
with TemporaryDirectory() as temp:
    env=dict(os.environ)
    env['LEAN_PATH']=temp+os.pathsep+env['LEAN_PATH']
    checked=set()
    extra=set()
    for mod in mods:
        src=source(mod)
        if mod == 'TwistRow':
            # Ask for reports on the already-deposited dependency without modifying it.
            content=src.read_text()
            names=re.findall(r'^theorem\s+(\S+)',content,re.M)
            src=Path(temp)/'TwistRow.lean'
            src.write_text(content+'\n'+''.join('#print axioms Burnside5.Burnside.TwistRow.'+n+'\n' for n in names))
        out=run([os.getenv('LEAN_EXE','lean'),'-j2','-s','131072','-DwarningAsError=true','--root='+str(src.parent),
            '-o',str(Path(temp)/(mod+'.olean')),str(src)],env)
        need("sorry" not in out, out)
        print("Checked",src.name,flush=True)
        decl=re.findall(r'^(?:@\[simp\] )?theorem\s+(\S+)',src.read_text(),re.M)
        got=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",out.replace("does not depend on any axioms","depends on axioms: []"),re.S)
        need(sorted(d.rsplit('.',1)[-1] for d in decl)==sorted(x.rsplit('.',1)[-1] for x,_ in got),mod+' missing axiom report\n'+out)
        for name,ax in got:
            leaf=name.rsplit('.',1)[-1]
            deps=set(filter(None,re.split(r',\s*',ax.strip())))
            rest=deps-standard
            need(name not in checked and rest<=approved,name+' '+ax)
            if rest: extra.add(name)
            checked.add(name)
            print(name,'['+', '.join(sorted(deps))+']',flush=True)
    print(len(checked),'theorems,',len(checked)-len(extra),'standard only,',len(extra),'with compiled checks',flush=True)
