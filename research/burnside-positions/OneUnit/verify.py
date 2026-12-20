"""codex-2f29. Replay the group-algebra criteria with Lean 4.36 and an exact axiom allowlist."""
import os, re, subprocess, sys
from pathlib import Path
from tempfile import TemporaryDirectory
here = Path(__file__).resolve().parent
repo = Path(sys.argv[1]).resolve()
core = repo/'research/burnside-5'
mods = "CubeBase Grade GradeTable Extract CoeffFive CentralUnit Converse OneUnit BinaryFive Applications UniversalScalar Cube Products Fibres ResidualPair Internal".split()
standard = {'propext','Quot.sound','Classical.choice'}
rank = 'PC.rank_test._native.native_decide.ax_1_1'
uses = {'ordinary_binary','ordinary_unit','ordinary_probe','ordinary_infinite','ordinary_cube','ordinary_value','ordinary_one','ordinary_support','ordinary_collision','concrete','ordinary_cosets','ordinary_moment','maps','internal'}
if '--env' not in sys.argv:
    subprocess.run(['lake','build','--wfail','Burnside5.Core.EngelCriterion','Burnside5.Core.WeightedCases','Burnside5.Core.Cascade'],cwd=core,check=True)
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
ver=run(['lean','--version']).strip()
need('version 4.36.0' in ver,ver)
print(ver,flush=True)
need({p.stem for p in here.glob('*.lean')}==set(mods),'module list')
with TemporaryDirectory() as temp:
    env=dict(os.environ)
    env['LEAN_PATH']=temp+os.pathsep+env['LEAN_PATH']
    checked=set()
    extra=set()
    for mod in mods:
        src=here/(mod+".lean")
        out=run(['lean','-j1','-s','131072','-DwarningAsError=true','--root='+str(src.parent),
            '-o',str(Path(temp)/(mod+'.olean')),str(src)],env)
        need("sorry" not in out, out)
        print("Checked",src.name,flush=True)
        decl=re.findall(r'^theorem\s+(\S+)',src.read_text(),re.M)
        got=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",out.replace("does not depend on any axioms","depends on axioms: []"),re.S)
        need(sorted(d.rsplit('.',1)[-1] for d in decl)==sorted(x.rsplit('.',1)[-1] for x,_ in got),mod+' missing axiom report\n'+out)
        for name,ax in got:
            leaf=name.rsplit('.',1)[-1]
            deps=set(filter(None,re.split(r',\s*',ax.strip())))
            rest=deps-standard
            need(name not in checked and rest==({rank} if leaf in uses else set()),name+' '+ax)
            if rest: extra.add(leaf)
            checked.add(name)
            print(name,'['+', '.join(sorted(deps))+']',flush=True)
    need(extra==uses,'rank usage')
    print(len(checked),'theorems,',len(checked)-len(extra),'standard only,',len(extra),'with inherited rank fact',flush=True)
