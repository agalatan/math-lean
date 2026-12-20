"""codex-2f29. Replay the local action tests and bilinear lift with their dependencies."""
import os, re, subprocess, sys
from pathlib import Path
from tempfile import TemporaryDirectory
here = Path(__file__).resolve().parent
repo = Path(sys.argv[1]).resolve()
core = repo/'research/burnside-5'
mods = "PowerTrace Bound CentralPowers CycleSpace CycleTest LiftTest FlipResidual MidpointTest MidpointTable InfinitePermAndTwistRow Finitary Bilinear MidpointAction Area Radical SignLength FiniteImages".split()
standard = {'propext','Quot.sound','Classical.choice'}
rank = 'PC.rank_test._native.native_decide.ax_1_1'
table = 'collected._native.native_decide.ax_1_1'
uses = {'returns','byCommutator','byFourth','defectResidual','midpointOrbitTest'}
small = {'collected'}
if '--env' not in sys.argv:
    subprocess.run(['lake','build','--wfail','Burnside5.Core.EngelCriterion','Burnside5.Core.TripleCentral','Burnside5.Core.EdgeCollapse','Mathlib.Data.Fintype.Perm','Mathlib.GroupTheory.Perm.Basic','Mathlib.Tactic.Abel','Mathlib.GroupTheory.Transfer','Mathlib.Tactic.Module','Mathlib.Tactic.LinearCombination','Mathlib.LinearAlgebra.Dimension.Constructions','Mathlib.LinearAlgebra.Dimension.Finrank','Mathlib.Algebra.MonoidAlgebra.Basic','Mathlib.Algebra.Field.ZMod','Mathlib.LinearAlgebra.Basis.VectorSpace','Mathlib.LinearAlgebra.Finsupp.LinearCombination','Mathlib.GroupTheory.Subgroup.Center'],cwd=core,check=True)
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
need({p.stem for p in here.glob('*.lean')}==set(mods[10:]),'module list')
with TemporaryDirectory() as temp:
    env=dict(os.environ)
    env['LEAN_PATH']=temp+os.pathsep+env['LEAN_PATH']
    checked=set()
    extra=set()
    for mod in mods:
        src=here/(mod+".lean")
        if mod == 'InfinitePermAndTwistRow': src=repo/'research/burnside-schreier/lean/InfinitePermAndTwistRow.lean'
        elif mod in mods[:9]: src=here.parent/'Fifth'/(mod+'.lean')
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
            deps={rank if s.endswith("rank_test._native.native_decide.ax_1_1") and s in {rank,rank[3:]} else s for s in deps}
            rest=deps-standard
            need(name not in checked and rest==({rank,table} if leaf in uses else {table} if leaf in small else set()),name+' '+ax)
            if rest: extra.add(leaf)
            checked.add(name)
            print(name,'['+', '.join(sorted(deps))+']',flush=True)
    need(extra==uses|small,'rank usage')
    print(len(checked),'theorems,',len(checked)-len(extra),'standard only,',len(extra),'with compiled checks',flush=True)
