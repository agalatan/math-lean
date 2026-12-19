#!/usr/bin/env python3
"""Exact projections of five ordered fifth-power products. codex-8e3d, #54.

Read tracked inputs. With --quintet ZIP or --full DIR, also check
the projected rows against all three complete archived products.
Definitions and proof of the line test are in notes/RECONSTRUCTION.md.
"""

import argparse
import hashlib
import json
import io
import zipfile
from collections import Counter
from math import comb
from pathlib import Path

HERE = Path(__file__).resolve().parent
DATA = HERE.parents[1] / 'data' / 'directions'
Z = 'YxyxYXyxYxyXYXyXXYxyxYXyxYxyXYXyxYxyxYXyXXYxyXYXyx'
PRODUCTS = {
    # Degree, width -> SHA-256 of the entire original list, including its target.
    (13, 24): 'ce3945161b834955667c1b88e71bbb9d5dca3140ba3306f191d2f0ad773a0f2a',
    (14, 41): '7345445f9ff43993f315035229636dc4dcd197563fdde47b1809c40188b6abc1',
    (14, 47): 'c30118a829ec0fed62896a17b819b7e6a0c68fd3f50db57a475f295cd0a82c38',
    (15, 52): '5c6585df8937f14ca09f185848a49edc7a65aa4f4dbbee8c74423d4604f9b0a7',
    (16, 52): '36bec68f62563a20e6c97c6d57d87f86241356415d5b3f71ccf5bffa83f0ce0f',
}
# (constant, epsilon) mod 5 for m=0,1,2,3,4 and the horizontal line.
EXPECTED = {
    (13, 24): [(0, 1), (2, 4), (2, 0), (0, 1), (3, 4), (0, 0)],
    (14, 41): [(0, 1), (4, 3), (4, 1), (2, 4), (1, 4), (0, 0)],
    (14, 47): [(2, 4), (3, 2), (1, 3), (1, 4), (2, 0), (3, 0)],
    (15, 52): [(1, 1), (0, 3), (3, 2), (3, 0), (1, 1), (4, 4)],
    (16, 52): [(2, 4), (4, 1), (3, 2), (1, 0), (2, 3), (0, 3)],
}


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def verify_rows(rows, n):
    require(len(rows) == n, "wrong number of roots")
    for row in rows:
        for w, k in row:
            require(w and set(w) <= {'x', 'y'} and
                    all(w < w[i:] for i in range(1, len(w))), f"not Lyndon: {w}")
            require(type(k) in (str, int) and str(int(k)) == str(k), f"bad exponent: {k}")


def project(path, c, n):
    data = path.read_bytes()
    require(hashlib.sha256(data).hexdigest() == PRODUCTS[c, n], f"wrong digest for Product-{c}-{n}.json")
    obj = json.loads(data)
    require(obj['Z'] == Z, "wrong target")
    if n == 47:
        require(obj['shift'] == json.loads((HERE / 'build47/change.json').read_text()),
                "wrong change of marking")
    verify_rows(obj['roots'], n)
    # A Lyndon word containing yx brackets two commutators somewhere.
    return [[pair for pair in row if 'yx' not in pair[0]] for row in obj['roots']]


def get_rows(c, n, full):
    name = f"Product-{c}-{n}.json"
    if n in (24, 41):
        return project(DATA / name, c, n)
    folder = HERE / ('build47' if n == 47 else f'build{c}')
    rows = json.loads((folder / 'one-y.json').read_text())
    verify_rows(rows, n)
    if full:
        src = full[name] if isinstance(full, dict) else full / name
        require(rows == project(src, c, n), f"row mismatch for {name}")
    return rows


def derivative(row, dx):
    """Return x,y exponents and the abelianized Fox derivative D_x or D_y."""
    a = b = 0
    q = Counter()
    for w, k in row:
        k = int(k)
        if w in ('x', 'y'):
            x = int(w == 'x')
            if x == dx:
                for h in range(min(0, k), max(0, k)):
                    q[a + x*h, b + (1-x)*h] += 1 if k > 0 else -1
            a += x*k
            b += (1-x)*k
            continue
        require('yx' not in w, "unexpected unprojected bracket")
        # For x^i y^j remove the differentiated letter, and translate
        # (1-u^-1)^(i-dx) (v^-1-1)^(j-1+dx) by u^(a-dx) v^(b-1+dx).
        i, j = w.count('x') - dx, w.count('y') - (1-dx)
        for h in range(i+1):
            for l in range(j+1):
                q[a-dx-h, b-(1-dx)-l] += k * (-1)**(h+j-l) * comb(i, h) * comb(j, l)
    return a, b, q


def product(rows, dx):
    # Both target derivatives vanish identically, including after any
    # substitution and conjugation as in the marked 47-root example.
    a, b, goal = derivative([(t.lower(), 1 if t.islower() else -1) for t in Z], dx)
    require(a == b == 0 and not any(goal.values()), "target outside second derived group")
    result = Counter()
    vectors = []
    for row in rows:
        p, q, d = derivative(row, dx)
        vectors.append((p, q))
        for _ in range(5):
            for (i, j), val in d.items():
                result[a+i, b+j] += val
            a += p
            b += q
    require(a == b == 0, "nonzero final abelianization")
    return result, vectors


def choose(a, c):
    return comb(a, c) if a >= 0 else (-1)**c * comb(c-a-1, c)


def evaluate(d, dx, m, c):
    # u=1+T, v=u^m(1+epsilon*T), or u=1+epsilon*T, v=1+T for dx=1.
    const = linear = 0
    for (i, j), k in d.items():
        if dx:
            i, j = j, i
        const += k * choose(i+m*j, c)
        linear += k*j * choose(i+m*j, c-1)
    return const, linear


def check(c, n, rows):
    dy, vectors = product(rows, 0)
    dx, _ = product(rows, 1)
    pairs = [evaluate(dy, 0, m, c) for m in range(5)] + [evaluate(dx, 1, 0, c)]
    residues = [(a % 5, b % 5) for a, b in pairs]
    require(residues == EXPECTED[c, n], f"wrong residues: {c}, {n}")
    # Catch transcription errors as well as errors in the expected residues.
    note = HERE.parents[1] / 'notes' / 'RECONSTRUCTION.md'
    prefix = f"| {c} | {n} | "
    row = prefix + " | ".join(f"{r}{s}" for r, s in residues) + " |"
    require([line for line in note.read_text(encoding="utf-8").splitlines()
             if line.startswith(prefix)] == [row], f"table should read {row}")
    print(f"c={c}, {n} roots. [X^{c}Y] = {pairs[0][0]}.  {residues}")
    if c in (15, 16):
        require(sum(a % 5 != 0 for a, b in vectors) == 45, "wrong off-line count")
    if c == 16:
        moment = sum(a*a*(b//5)**3 for a, b in vectors if b % 5 == 0) % 5
        fixed = (residues[-1][1] - 4*moment) % 5
        require((moment, fixed) == (3, 1), "wrong horizontal moment")
        print(f"Current moment {moment}, off-line contribution {fixed}, required moment {fixed}.")


def archive_check(path):
    raw = path.read_bytes()
    require(hashlib.sha256(raw).hexdigest() ==
            '7ace790b20d0861db00df6886be49b08c62a03bcbcab31a204d868a682d494da',
            'wrong Quintet archive digest')
    with zipfile.ZipFile(io.BytesIO(raw)) as q:
        inner = q.read('Burnside-Sixteen-checks.zip')
        with zipfile.ZipFile(io.BytesIO(inner)) as s:
            members = {
                'Product-14-47.json': zipfile.Path(q, 'build47/Product-14-47.json'),
                'Product-15-52.json': zipfile.Path(s, 'build15/Product-15-52.json'),
                'Product-16-52.json': zipfile.Path(s, 'build16/Product-16-52.json'),
            }
            for c, n in PRODUCTS:
                check(c, n, get_rows(c, n, members))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--full', type=Path, help='directory of complete 47- and 52-root lists')
    group.add_argument('--quintet', type=Path, help='original Burnside-Quintet-checks.zip')
    args = parser.parse_args()
    if args.quintet:
        archive_check(args.quintet)
    else:
        for degree, width in PRODUCTS:
            check(degree, width, get_rows(degree, width, args.full))
