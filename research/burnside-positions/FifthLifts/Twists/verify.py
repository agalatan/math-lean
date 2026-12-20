"""Rebuild the transfer theorems with #163 and check all reported dependencies."""
import os
import ast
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
new = [here / (n + '.lean') for n in (
    'Grid', 'Syllable', 'ModelFast', 'Encode', 'Table', 'Gauge', 'LocalCheck', 'Kernel',
    'ResidualBasis', 'Downstairs', 'TargetWords', 'PairTest', 'PathTest', 'TwistLift', 'TwoLines')]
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


def native(name, index=1):
    return f'{name}._native.native_decide.ax_1_{index}'


roundtrip = {native('roundtrip')}
cert = roundtrip | {native('certificate')}
edges = roundtrip | {native('checks'), native('checks', 2)}
generation = edges | cert | {native('tree')}
expected['covers'] = roundtrip
for theorem in ['at_one', 'right_x', 'right_y']:
    expected[theorem] = cert
expected['checks'] = edges
expected['short_basis'] = generation | {native('strings'), native('strings', 2)}
expected['short_test'] = expected['short_basis'] | axis
expected['test_pair'] = expected['short_test'] | pc
expected['normal_tests'] = expected['kills'] = expected['short_test']
for theorem in ['generate', 'ordinary', 'positive', 'negative']:
    expected[theorem] = generation
for theorem in ['downstairs', 'infinite_witness']:
    expected[theorem] = generation | axis


def normalize(s):
    # Lean displays prefixes and inaccessible-name markers for imported private declarations.
    s = s.strip().rstrip('✝')
    return re.sub(r'^(?:Fifth\.)?(?:Encode|Gauge|LocalCheck|Kernel)\.', '', s)


if {p.stem for p in here.glob('*.lean')} != {p.stem for p in new}:
    raise RuntimeError('Update the local module list')
sys.path.insert(0, str(here))
sys.dont_write_bytecode = True
from make_table import generate
if (here / 'Table.lean').read_text() != generate():
    raise RuntimeError('Regenerate Table.lean')
tables = subprocess.check_output([sys.executable, str(here / 'gauge_data.py')], text=True)
if tables.strip() not in (here / 'Gauge.lean').read_text():
    raise RuntimeError('Regenerate the two route tables in Gauge.lean')
word_output = subprocess.check_output(
    [sys.executable, str(here / 'basis_check.py'), '--words'], text=True)
target = (here / 'TargetWords.lean').read_text().split('private def expand')[0]
lists = [ast.literal_eval(t) for t in re.findall(r'\["[a-zA-Z",\s]+\]', target)]
printed = [s for s in word_output.splitlines() if s.startswith('k=')]
if len(lists) != 2 or len(printed) != 2:
    raise RuntimeError('Expected two explicit word lists')
for terms, block in zip(lists, word_output.split('k=')[1:]):
    conjugators = re.findall(r'  E   g = (\S+)', block)
    if terms != ['' if g == '1' else g for g in conjugators]:
        raise RuntimeError('Conjugators differ from the spanning tree')
    print('k=' + block.splitlines()[0], 'maximum conjugator length', max(map(len, terms)))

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
                extra = {normalize(s) for s in deps.split(',')} - standard
                if extra != expected.get(name.split('.')[-1], set()):
                    raise RuntimeError((name, extra))
                print(name, sorted(extra) if extra else 'standard only')
