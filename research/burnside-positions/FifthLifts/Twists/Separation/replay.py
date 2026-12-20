"""codex-2f29. Cross-check the data against Lean and replay the exact finite computations."""
import argparse
import ast
from collections import Counter
from pathlib import Path
import re
import subprocess
import sys
import tempfile

if not __debug__:
    raise RuntimeError("Run without -O")
sys.dont_write_bytecode = True
here = Path(__file__).resolve().parent
graph = here / 'graph'
row = here / 'row'


def inputs(repo):
    """Check all copies of the 26 strings, the matrix coefficients and the two words."""
    src = repo / 'research/burnside-positions/FifthLifts/Twists/TargetWords.lean'
    target = src.read_text().split('private def expand')[0]
    lists = [ast.literal_eval(t) for t in re.findall(r'\["[a-zA-Z",\s]+\]', target)]
    assert [len(t) for t in lists] == [12, 14]
    for name in ['Six.cpp', 'Separate.cpp']:
        cpp = (graph / name).read_text()
        assert lists == [ast.literal_eval('[' + s + ']')
                         for s in re.findall(r'\{("[xXyY",\s]+)\}', cpp)]
    sys.path.insert(0, str(row))
    import check
    import small
    assert lists == [check.plus, check.minus]
    matrices = (here / 'lean/Small.lean').read_text()
    raw = matrices.split('def entries', 1)[1].split(':=', 1)[1].split('abbrev M', 1)[0].strip()
    values = ast.literal_eval(raw)
    assert [[(i, j, c) for (i, j), c in m.items()] for m in small.S] == values
    w = repo / 'research/burnside-5/Burnside5/Core/FortyTwo.lean'
    assert f'def letters := "{check.W}"' in w.read_text()
    assert f'Word W=parse("{check.W}")' in (graph / 'Separate.cpp').read_text()
    assert check.E == 'YXYxyXyx'
    for word in (check.W, check.E):
        assert f'"{word}"' in matrices and f'"{word}"' in (row / 'small.py').read_text()
    print('Matched both lists, W, E and the sparse matrices.', flush=True)


def run_graph(tmp, full):
    edge = tmp / 'Edge.cpp'
    with (graph / 'Edge.patch').open('rb') as patch:
        subprocess.run(['patch', '-s', '-o', str(edge), 'Separate.cpp'], cwd=graph,
                       stdin=patch, check=True)
    for name, src in [('six', graph / 'Six.cpp'), ('sep', graph / 'Separate.cpp'), ('edge', edge)]:
        subprocess.run(['c++', '-O3', '-std=c++20', str(src), '-o', str(tmp / name)], check=True)
    scan = subprocess.check_output([tmp / 'six'], text=True).splitlines()
    counts = Counter((int(k), int(n)) for k, _, n, _ in (line.split() for line in scan))
    assert {k: v for k, v in counts.items() if k[1]} == {
        (2, -2): 1, (2, 1): 120, (3, -2): 30, (3, 1): 202, (3, 5): 5}
    print('Six-column scan checked.', flush=True)
    saved = (graph / 'Results.txt').read_text().strip().split('\n\n')[1:]
    assert len(saved) == 4
    for block, name, sign in zip(saved, ['sep', 'sep', 'edge', 'edge'], [0, 1, 0, 1]):
        cap = 2000 if name == 'sep' else 1360
        args = f'{sign} 15 12 4 {cap} 10 4' if full else f'{sign} 9 6 4 25 4 2'
        print(name, args, flush=True)
        result = subprocess.check_output([tmp / name, *args.split()], text=True)
        if full:
            assert f'{name} {args}\n{result.rstrip()}' == block
        print(result.strip(), flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('repo', type=Path)
    parser.add_argument('--full', action='store_true', help='large graphs, allow 24 GiB free memory')
    args = parser.parse_args()
    inputs(args.repo.resolve())
    for name in ('check.py', 'small.py', 'rebuild.py'):
        subprocess.run([sys.executable, '-B', str(row / name)], check=True)
    with tempfile.TemporaryDirectory() as tmp:
        run_graph(Path(tmp), args.full)
