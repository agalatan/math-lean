#!/usr/bin/env python3
"""Replay one research calculation in a fresh temporary directory. codex-8e3d.

Only the chosen job runs. The 15/16 lifts and review15c require significant
memory/time. See notes/RECONSTRUCTION.md for dependencies, scope and inputs.
"""
import argparse
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

from one_y import HERE, PRODUCTS, project, get_rows, require


def run(folder, *cmd):
    print('+', folder.name, *cmd, flush=True)
    subprocess.run(cmd, check=True, cwd=folder)


def lift_24(tmp):
    folder = shutil.copytree(HERE / 'product24', tmp / 'product24')
    shutil.copyfile(HERE.parent / 'widths/low.json', folder / 'low.json')
    run(folder, 'node', 'fit.mjs', 'low')
    run(folder, 'node', 'lift58.mjs', 'low')
    dense = folder / 'lowlift.json'
    require(project(dense, 13, 24) == get_rows(13, 24, None), 'dense list mismatch')
    run(folder, 'node', HERE / 'Check-24.mjs', dense)
    run(folder, 'node', 'fit.mjs', 'low3')
    run(folder, 'node', 'patch.mjs')
    run(folder, 'node', 'lift58.mjs', 'lowM')
    run(folder, 'node', 'divide.mjs', 'lowMlift.json', '13')
    compact = folder / 'Compact-13-24.json'
    digest = hashlib.sha256(compact.read_bytes()).hexdigest()
    require(digest == '92b3eb5aee6b32800e0cfcae33b39eb499bafe90839e77f1fef523e250a99885',
            'compact list mismatch')
    run(folder, 'node', 'compact.mjs')
    run(folder, 'node', HERE / 'Check-24.mjs', compact)
    print('Both class 13 lists match their original digests.')


def lift(tmp, c, n, src):
    folder = shutil.copytree(HERE / src, tmp / src)
    if c == 16:
        shutil.copyfile(HERE / 'build15/low.json', folder / 'low.json')
        run(folder, 'node', 'columns.mjs')
        run(folder, os.environ.get('CXX', 'c++'), '-O3', '-std=c++17', 'fit.cpp', '-o', 'fit')
        matrix = json.loads((folder / 'matrix.json').read_text())
        run(folder, './fit', *(str(matrix[key]) for key in ('eq', 'm', 'baseCount')))
        run(folder, 'node', 'finish.mjs')
    else:
        run(folder, 'node', 'fit.mjs')
    result = folder / f'Product-{c}-{n}.json'
    checker = ['node', '--max-old-space-size=4550', 'integral.mjs']
    run(folder, *checker, 'seed.json', result)
    require(project(result, c, n) == get_rows(c, n, None), 'projected rows differ')
    print(result.name, 'matches', PRODUCTS[c, n])
    run(folder, *checker, result)


def review(tmp):
    src = shutil.copytree(HERE / 'review15c', tmp / 'review15c')
    folder = shutil.copytree(HERE / 'fifteen73', tmp / 'fifteen73')
    for fname in ('logs14.mjs', 'shift.mjs'):
        run(folder, 'node', fname, '14')
    run(src, os.environ.get('CXX', 'c++'), '-O3', '-std=c++17', '-fPIC',
        '-shared', 'field.cpp', '-o', 'field.so')
    os.environ.pop('PYTHONOPTIMIZE', None)
    for param in ('OPENBLAS_NUM_THREADS', 'OMP_NUM_THREADS', 'MKL_NUM_THREADS'):
        os.environ[param] = '1'
    run(folder, sys.executable, '-B', '-u', src / 'audit.py')


def high(tmp):
    folder = shutil.copytree(HERE / 'high', tmp / 'high')
    table = tmp / 'formal/Burnside/HWWData.lean'
    table.parent.mkdir(parents=True)
    shutil.copyfile(HERE.parents[1] / 'Burnside5/Core/HWWData.lean', table)
    for f in sorted(folder.glob('*.mjs')):
        run(folder, 'node', f)


def extreme(tmp):
    run(tmp, os.environ.get('CXX', 'c++'), '-O3', '-std=c++17',
        HERE / 'solvable54/extreme.cpp', '-o', 'extreme')
    run(tmp, './extreme', '20')


JOBS = {
    'product24': lift_24,
    'build47': lambda t: lift(t, 14, 47, 'build47'),
    'build15': lambda t: lift(t, 15, 52, 'build15'),
    'build16': lambda t: lift(t, 16, 52, 'build16'),
    'review15c': review,
    'high': high,
    'extreme': extreme,
}

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('job', choices=JOBS)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='math-lean-codex-8e3d-reconstruction-') as name:
        JOBS[args.job](Path(name))
