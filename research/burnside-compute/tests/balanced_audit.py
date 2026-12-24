"""Check the signed J2 traces and a necessary four-cell bound. codex-1e9f, #863.

Run with Python 3.10+ and Node. An optional binary argument also repeats both searches.
"""
from functools import lru_cache
from itertools import combinations_with_replacement, product
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(HERE / "verifier"))
sys.path.insert(0, str(HERE.parent / "burnside-star/rank"))
import Cut
import Width
import verify_cert as vc

if not __debug__:
    raise RuntimeError("Run this research check without -O")

T = "AABAb AABab AAbAB AAbaB".split()
U = "ABBaB ABBab ABaBB ABabb".split()
CASES = (
    ("full1", Cut.Y1 * 5, "2322011102", 160, (6, 127), (8, 160)),
    ("full2", vc.inv_word(Cut.Y2) * 5, "3011211043", 180, (7, 145), (7, 174)),
)


@lru_cache(None)
def orbit(v):
    # Multiply in Z[zeta], reducing modulo 1+zeta+...+zeta^4.
    return frozenset(tuple(x - a[4] for x in a[:4])
                     for i in range(5) for a in [Cut.rotate(v + (0,), i)])


def key(rows):
    # Quotient by independent row rotations and a common cyclic shift.
    s = tuple(min(orbit(v)) for v in rows)
    return min(s[i:] + s[:i] for i in range(5))


@lru_cache(None)
def shifted(word, root):
    # In this orientation root^5 touches a single row. Allow all its placements.
    swap = root in T
    rows = Cut.translations(word, swap)
    support = [v for v in Cut.translations(root * 5, swap) if any(v)]
    assert len(support) == 1
    result = set()
    for i, v in enumerate(rows):
        for u in orbit(support[0]):
            changed = rows.copy()
            changed[i] = tuple(x + y for x, y in zip(v, u))
            result.add(key(changed))
    return result


def check_columns():
    # Exhaust all cyclically balanced fifths of length five, up to rotation/inversion.
    roots = Width.types(5)
    assert len(roots) == 16
    for root in roots:
        if root not in T + U:
            for swap in (False, True):
                assert not any(any(v) for v in Cut.translations(root * 5, swap))
    # Only these six slots are needed. All other roots have zero projection here.
    columns = Width.rows([r * 5 for r in roots])
    proj = {r: tuple(c[i] for i in (14, 16, 17, 19, 20, 22))
            for r, c in zip(roots, columns)}
    assert all(not any(proj[r]) for r in roots if r not in T + U)
    signed = list(product(T + U, (-1, 1)))
    for n in (1, 2, 3):
        for cells in combinations_with_replacement(signed, n):
            if all(sum(s * proj[r][i] for r, s in cells) % 5 == 0 for i in range(6)):
                assert n == 2 and cells[0] == (cells[1][0], -cells[1][1])
    short = [w * 5 for n in range(1, 5) for w in Width.types(n)]
    assert all(not any(c[13:]) for c in Width.rows(short))
    Cut.check()  # includes all words of lengths 1 through 4 in both markings


def traces(binary, guide, right, cap):
    p = subprocess.run([binary, "--word", Cut.J2, "--word-b", right, "--width", "8",
                        "--depth", "12", "--cap", str(cap), "--metric", "either",
                        "--guide", guide, "--trace"], capture_output=True, text=True)
    lines = p.stderr.splitlines()
    assert p.returncode == 1 and not p.stdout and lines[-1] == "NO_HIT", p.stderr
    return [json.loads(line) for line in lines[:-1] if '"turns"' in line]


def check_case(binary, guide, right, aim, cap, first_a, first_b):
    saved = Path(__file__).with_name(guide + ".jsonl")
    records = [json.loads(line) for line in saved.read_text().splitlines()]
    if binary:
        assert traces(binary, guide, right, cap) == records
    arms = {"A": [], "B": []}
    for record in records:
        arm = record["arm"]
        sec = vc.parse_stream(record["turns"].splitlines())[3]["PATH " + arm]
        start, end, _, peak = vc.replay_cyclic_chain(sec["start"], sec["cyc_turns"], 5)
        assert start == vc.canon_cyc(Cut.J2 if arm == "A" else right)
        assert end == record["word"]
        arms[arm].append((record["layer"], peak, end))
    a, b = arms["A"], arms["B"]
    for path, first in ((a, first_a), (b, first_b)):
        assert path[0][:2] == first
        assert [x[0] for x in path] == list(range(first[0], 13))
    coords = Width.rows([word for _, _, word in a + b])
    assert all(c[13:] == tuple(map(int, aim)) for c in coords)
    assert set(coords[:len(a)]).isdisjoint(coords[len(a):])
    # With no visible moves the raw keys must coincide. With two opposite
    # moves of one type we may move the negative term to the other side.
    for left, right_arm in product(a, b):
        x, y = left[2], right_arm[2]
        for swap in (False, True):
            assert key(Cut.translations(x, swap)) != key(Cut.translations(y, swap))
        for root in T + U:
            assert shifted(x, root).isdisjoint(shifted(y, root))
    print(guide, aim, first_a, first_b, len(a) * len(b), "pairs need >=4 T/U cells")


if __name__ == "__main__":
    if len(sys.argv) > 2:
        raise SystemExit("usage: python3 balanced_audit.py [path-to-balanced]")
    check_columns()
    for case in CASES:
        check_case(Path(sys.argv[1]).resolve() if len(sys.argv) == 2 else None, *case)
