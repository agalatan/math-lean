#!/usr/bin/env python3
"""Replay in a fresh directory, with Lean and matching Mathlib already available."""
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path
import tempfile, os, re, subprocess, sys
home = Path(__file__).resolve().parent
repo = Path(sys.argv[1]).resolve()
front = repo / 'research' / 'burnside-frontier' / 'lean'
lean = os.environ.get('LEAN', 'lean')
# The generated 1.1 MB module exceeds the per-file deposit limit.
bundle = tempfile.TemporaryDirectory(prefix='codex-2f29-bundle-')
generated = Path(bundle.name)
(generated/'Audit4').mkdir()
bundleFile = generated/'Audit4/Bundle.lean'
subprocess.run(['bash', str(home/'Generators/Replay.sh'), str(bundleFile)], check=True)
paths = {}
deps = {}
def visit(n):
    if n in deps or n.startswith('Mathlib.'):
        return
    root = home if n.startswith(('Audit.','Audit2.','Audit3.','Audit4.','Audit5.','Audit6.','Audit7.')) else front
    if n == "Audit4.Bundle":
        root = generated
    file = root / (n.replace('.', '/') + '.lean')
    src = file.read_text()
    if root in (home, generated) and re.search(r'\b(sorry|axiom|admit|native_decide|unsafe|implemented_by)\b', src):
        raise AssertionError(n)
    paths[n] = (file, root)
    deps[n] = {m for m in re.findall(r'^import (\S+)', src, re.M) if not m.startswith('Mathlib.')}
    for m in sorted(deps[n]):
        visit(m)
for top in ['Audit.End', 'Audit.Five', 'Audit2.Witness', 'Audit3.Goal','Audit4.Geometry','Audit5.Descent','Audit6.Fifty','Audit7.Mixed','Audit7.Turn','Audit7.Cyclic']:
    visit(top)
assert len(paths) == 59
assert set(p for p,r in paths.values() if r == home) == (set((home/'Audit').glob('*.lean')) | set((home/'Audit2').glob('*.lean')) | set((home/'Audit3').glob('*.lean')) | set((home/'Audit4').glob('*.lean')) | set((home/'Audit5').glob('*.lean')) | set((home/'Audit6').glob('*.lean')) | set((home/'Audit7').glob('*.lean')))
def build(n):
    file,root = paths[n]
    dest = temp/(n.replace('.', '/')+'.olean')
    dest.parent.mkdir(exist_ok=True,parents=True)
    p = subprocess.run([lean,'-j2','-s','131072','-DwarningAsError=true','--root', str(root),
                        '-o',str(dest),str(file)], env=env, text=True, stdout=subprocess.PIPE,
                        stderr=subprocess.STDOUT)
    if p.returncode:
        print(p.stdout,flush=True)
        p.check_returncode()
    if root in (home, generated):
        raw = p.stdout.replace('does not depend on any axioms','depends on axioms: []')
        matches = re.findall(r'depends on axioms: \[(.*?)\]',raw,re.S)
        assert len(matches)==file.read_text().count('#print axioms'),n
        for match in matches:
            assert {a.strip() for a in match.split(',') if a.strip()} <= {'propext','Quot.sound','Classical.choice'}, (n,match)
        print(p.stdout,end='',flush=True)
    assert 'sorryAx' not in p.stdout
subprocess.run([lean,'--version'],check=True)
jobs = int(os.environ.get('JOBS', '2'))
with tempfile.TemporaryDirectory(prefix='watch125-') as d, ThreadPoolExecutor(max_workers=jobs) as pool:
    temp = Path(d)
    env = dict(os.environ, LEAN_PATH=str(temp)+os.pathsep+os.environ.get('LEAN_PATH',''))
    todo,done,running = set(deps),set(),{}
    while todo or running:
        for n in sorted(todo,key=lambda n:(n.startswith(('Audit.','Audit2.','Audit3.','Audit4.','Audit5.','Audit6.','Audit7.')),n)):
            if len(running)==jobs:
                break
            if deps[n] <= done:
                running[pool.submit(build,n)]=n
                todo.remove(n)
        assert running
        for f in wait(running, return_when=FIRST_COMPLETED).done:
            f.result()
            done.add(running[f])
            print(f'[{len(done)}/{len(paths)}]',running.pop(f),flush=True)
print('All 59 modules checked and local axiom reports passed.')
