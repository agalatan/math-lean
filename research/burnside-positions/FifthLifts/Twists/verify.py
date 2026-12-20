"""Rebuild the transfer theorems with #163 and check all reported dependencies."""
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

repo = Path(sys.argv[1]).resolve()
core = repo / 'research/burnside-5'
base = repo / 'research/burnside-positions/FifthLifts'
here = Path(__file__).resolve().parent
modules = [base / (n + '.lean') for n in ('Marker', 'Lamp', 'ReadFiber', 'Relations', 'LampCenter')]
modules.append(repo / 'research/burnside-schreier/lean/TwistTwoResidualAndQuotients.lean')
new = [here / (n + '.lean') for n in ('PathTest', 'TwistLift', 'TwoLines')]
modules.extend(new)
if '--env' not in sys.argv:
    local = {s.stem for s in modules}
    targets = sorted({dep for src in modules for dep in
                      re.findall(r'^import (\S+)', src.read_text(), re.M) if dep not in local})
    subprocess.run(['lake', 'build', '--wfail', *targets], cwd=core, check=True)
    subprocess.run(['lake', 'env', sys.executable, str(here / 'verify.py'), str(repo), '--env'],
                   cwd=core, check=True)
    raise SystemExit

standard = {'propext', 'Classical.choice', 'Quot.sound'}
axis = {f'Axis.pass{a}._native.native_decide.ax_1_1' for a in 'AB'}
pc = {'PC.rank_test._native.native_decide.ax_1_1'}
expected = {'long_zero': axis, 'centers': axis, 'long_iff': axis | pc, 'both': axis | pc,
            'mixed': axis | pc}
with tempfile.TemporaryDirectory() as temp:
    env = dict(os.environ)
    env['LEAN_PATH'] = temp + os.pathsep + env['LEAN_PATH']
    for src in modules:
        print(src.name, flush=True)
        args = ['lean', '-j2', '-s', '131072', '-DwarningAsError=true', '--root=' + str(src.parent),
                '-o', str(Path(temp) / (src.stem + '.olean')), str(src)]
        p = subprocess.run(args, cwd=core, env=env, text=True, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT)
        if p.returncode:
            print(p.stdout)
            p.check_returncode()
        if src in new:
            names = re.findall(r'^theorem (\S+)', src.read_text(), re.M)
            reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", p.stdout)
            if [name.split('.')[-1] for name, _ in reports] != names:
                raise RuntimeError(p.stdout)
            for name, deps in reports:
                extra = {s.strip() for s in deps.split(',')} - standard
                if extra != expected.get(name.split('.')[-1], set()):
                    raise RuntimeError((name, extra))
                print(name, sorted(extra) if extra else 'standard only')
