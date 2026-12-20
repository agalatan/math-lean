"""codex-2f29. Rebuild and audit all public theorems in the separation experiment."""
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

here = Path(__file__).resolve().parent
if len(sys.argv) < 2:
    raise SystemExit("usage: python3 verify.py /path/to/math-lean")
repo = Path(sys.argv[1]).resolve()
core = repo / 'research/burnside-5'
positions = repo / 'research/burnside-positions'
twist = positions / 'FifthLifts/Twists'
modules = [repo / 'research/burnside-schreier/lean/TwistTwoResidualAndQuotients.lean',
           positions / 'TwistRow.lean']
modules.extend(twist / (name + '.lean') for name in (
    'Grid', 'Syllable', 'ModelFast', 'Encode', 'Table', 'Gauge', 'LocalCheck', 'Kernel',
    'ResidualBasis', 'Downstairs', 'TargetWords', 'PairTest'))
new = [here / 'lean' / (name + '.lean') for name in (
    'Separation', 'Checked', 'Fold', 'FiniteCheck', 'SingleMark', 'Plus', 'Minus', 'RawTrap',
    'Control', 'ControlCheck', 'Central', 'Small', 'MatrixPair',
    'MarkData', 'Marks', 'Translate', 'FiveFactors', 'PositiveTriple',
    'OmitGrid', 'OmitFour', 'Thirteen')]
modules.extend(new)
if '--env' not in sys.argv:
    local = {s.stem for s in modules}
    targets = sorted({dep for src in modules for dep in
                      re.findall(r'^import (\S+)', src.read_text(), re.M) if dep not in local})
    subprocess.run(['lake', 'build', '--wfail', *targets], cwd=core, check=True)
    subprocess.run(['lake', 'env', sys.executable, str(here / 'verify.py'), str(repo), '--env'],
                   cwd=core, check=True)
    raise SystemExit

if {src.stem for src in new} != {src.stem for src in (here / 'lean').glob('*.lean')}:
    raise RuntimeError('Update module list')
standard = {'propext', 'Classical.choice', 'Quot.sound'}
total = ordinary = 0
with tempfile.TemporaryDirectory() as temp:
    env = dict(os.environ)
    env['LEAN_PATH'] = temp + os.pathsep + env['LEAN_PATH']
    for src in modules:
        print(src.name, flush=True)
        args = ['lean', '-j2', '-s', '131072', '-DwarningAsError=true', '--root=' + str(src.parent),
                '-o', str(Path(temp) / (src.stem + '.olean')), str(src)]
        p = subprocess.run(args, cwd=core, env=env, text=True, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT)
        if p.returncode or 'sorryAx' in p.stdout:
            raise RuntimeError(p.stdout)
        if src in new:
            names = re.findall(r'^theorem (\S+)', src.read_text(), re.M)
            out = p.stdout.replace('does not depend on any axioms', 'depends on axioms: []')
            reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", out)
            if [name.split('.')[-1] for name, _ in reports] != names:
                raise RuntimeError(p.stdout)
            for name, deps in reports:
                extra = {s.strip() for s in deps.split(',') if s.strip()} - standard
                if any('._native.native_decide.ax_' not in s for s in extra):
                    raise RuntimeError((name, extra))
                if extra and src.stem not in {
                    'Small', 'MatrixPair', 'FiniteCheck', 'MarkData', 'Marks', 'Translate',
                    'OmitGrid', 'OmitFour', 'Thirteen'
                } and (
                    name.split('.')[-1] not in {'single_edge_iff', 'atFive', 'delayed'}
                ):
                    raise RuntimeError((name, extra))
                total += 1
                ordinary += not extra
                print(name, sorted(extra) if extra else 'standard only')
print(f'{total} public theorems, {ordinary} with standard axioms only')
