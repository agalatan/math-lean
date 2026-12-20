"""codex-2f29. Rebuild the finite Star checks with C++17 and Python 3."""
import argparse
from math import comb, gcd
import os
from pathlib import Path
import re
import subprocess as sp
import tempfile

from ReverseProof import verify

HERE = Path(__file__).resolve().parent
BASE = HERE.parent
DATA = BASE / "data"
RANK = (160, 449, 1296, 3640, 10142, 27916, 77030, 211203, 579316, 1585602, 4340531)


def cyclic_classes(n):
    """Burnside count for m syllable pairs, with rotations and inversion."""
    total = 0
    for m in range(1, n // 2 + 1):
        fixed = 0
        for rotation in range(m):
            d = gcd(rotation, m)
            t = m // d
            u, rem = divmod(n, t)
            if rem == 0 and 2*d <= u <= 4*d:
                fixed += 2**(2*d) * comb(2*d, u - 2*d)
        assert fixed % m == 0
        total += fixed // m
    assert total % 2 == 0
    return total // 2


def check_stage(text, n):
    ls = [l for l in text.splitlines() if l.startswith(f'n={n} ')]
    assert len(ls) == 2
    roots, pts, rk, nc = map(int, re.fullmatch(
        rf'n={n} roots=(\d+) points=(\d+) rank=(\d+) circuits=(\d+)', ls[0]).groups())
    # Count by the last syllable. Beyond the first, the factor is forced.
    cnt = [0]*(n+1)
    for i in range(1, n+1):
        cnt[i] = 4*(i<=2) + 2*cnt[i-1] + (2*cnt[i-2] if i>=2 else 0)
    assert sum(cnt) == 2*roots and RANK[n-5] == rk and rk+nc == roots and pts>0
    d = {k:int(v) for k,v in (t.split('=') for t in ls[1].split()[1:])}
    assert d['nonzero'] == d['bad'] == 0
    assert sum(v for k,v in d.items() if k not in ('nonzero','bad','hard')) == nc
    assert d['hard'] == (3 if n==15 else 0)
    if n == 15:
        assert pts == 493967394
        assert d == dict(duplicate=27867, repeat=3942, s0xy0=13729, s1xy0=29,
                         s1xy1=797, s2xy1=2, s3xy2=3, hard=3, nonzero=0, bad=0)
        hard = [s for s in text.splitlines() if s.startswith('hard b=')]
        assert hard == (DATA/'circuits.txt').read_text().splitlines()
    print(f"n={n} fifths={roots} rank={rk} dependencies={nc} nonzero=0", flush=True)


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-radius", type=int, default=10, choices=range(5,16))
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as work:
        def cmd(*a):
            return sp.check_output(a, cwd=BASE, text=True)

        def build(mod):
            exe = Path(work)/mod
            sp.run([os.environ.get("CXX", "c++"), "-std=c++17", "-Wall", "-Wextra",
                    "-Werror", "-O3", HERE/(mod+'.cpp'), '-o', exe], check=True)
            return exe

        verify(DATA)
        print("Verified both pentagons and all 20 literal conjugators")
        counts = cmd(build('Select'), '15')
        assert counts == (DATA/'select.txt').read_text()
        assert len(counts.splitlines()) == 14
        for n, row in enumerate(counts.splitlines(), 2):
            assert row.startswith(f"length={n} classes={cyclic_classes(n)} ")
        print("Checked representative counts for cyclic lengths 2 through 15")
        circuits = (DATA/'circuits.txt').read_text().splitlines()
        expected = [[(int(t[0]), t[2:]) for t in s.split()[5:]] for s in circuits]
        table = (HERE/'Sphere.cpp').read_text().split('tests={')[1].split('};')[0]
        src = [[(int(c), w) for c,w in re.findall(r'\{(\d),"([abAB]+)"\}',s)]
               for s in table.splitlines() if s.startswith('{{')]
        assert expected == src and len(src) == 3
        assert cmd(build('Sphere'),'5') == (DATA/'sphere.txt').read_text()
        print("Verified three sphere certificates on the stored circuits")
        ball = build('Ball')
        control = ''.join(cmd(ball, str(n), 'control') for n in (6,8,10))
        assert control == (DATA/'control.txt').read_text()
        assert control.count('area=333333') == control.count('nonzero=1 bad=0') == 3
        print("Checked reverse controls with nonzero area and zero first-character error")
        for n in range(5, args.max_radius+1):
            check_stage(cmd(ball, str(n)), n)
        print(f"Recomputed whole-root balls only through radius {args.max_radius}")


if __name__ == "__main__":
    main()
