"""Root-centred Mixed obstruction, codex-8e3d, #70. See notes/ROOTED.md.

Use the supplied graph constructor and final verifier with a smaller
centre set and larger length bounds. Requires GNU C++17 and 64-bit size_t.
"""
import argparse
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from replay import verified_inputs

L, M = 42, 14


def radius(k):
    return max(0, (M-k)//2, (L-5*k)//2, 6 if k <= 6 else 0)


def counts():
    # Normal forms in C5*C5, by final run length (one or two).
    one, two = 4, 0
    roots = {}
    for k in range(2, M+1):
        one, two = 2*(one+two), one
        # The four pure squares at length two are not mixed.
        roots[k] = (one+two-(4 if k == 2 else 0))//2
    assert sum(roots.values())+4 == 1605716
    # l is cyclic-core length in F, k is its reduced length in C5*C5.
    for l in range(2, max(M, L//5)+1):
        for h in range(max(M, L)+1):
            if 2*h+l <= M or 2*h+5*l <= L:
                for k in range(2, l+1):
                    assert h <= radius(k)
    print("Radii", [radius(k) for k in roots], flush=True)
    return roots


def adapt(src):
    # centers() still verifies all distinguished words. Start the BFS
    # only at vertex 1. No change to labels, folds or final path tests.
    for old, new in [
        ("vector<int> v(S.begin(),S.end());", "vector<int> v{1};"),
        ("168000000", "400000000"),
        ("120000000", "380000000"),
    ]:
        if src.count(old) != 1:
            raise ValueError(f"Unexpected graph source near {old!r}")
        src = src.replace(old, new)
    # Match the checkout used for the run, including the blank line.
    return src.replace("\n \n", "\n\n")


def run(folder, name, source, roots):
    cpp = folder / "test.cpp"
    binary = folder / "test"
    cpp.write_text(adapt(source.decode()))
    subprocess.run(["c++", "-std=c++17", "-O3", "-UNDEBUG", str(cpp), "-o", str(binary)], check=True)
    print(name, flush=True)
    p = subprocess.run([str(binary), str(L), str(M)], check=True, text=True, stdout=subprocess.PIPE)
    print(p.stdout, end="", flush=True)
    verify(name, p.stdout, roots)


def verify(name, output, roots):
    live, expected = {"CosetCover": (74204484, 26950852),
                      "OrbitCover": (255739081, 91202436)}[name]
    rows = [s.split() for s in output.splitlines()]
    assert [int(r[2]) for r in rows if r[:2] == ["half", "roots"]] == [sum(roots.values())+4]
    last = [r for r in rows if r[:2] == ["radius", str(radius(2))]]
    assert len(last) == 1 and int(last[0][last[0].index("live")+1]) == live
    replay = [list(map(int, row[1:])) for row in rows if row[:1] == ["replay"]]
    assert [r[0] for r in replay] == list(roots)
    for k, r, centres, tests in replay:
        assert r == radius(k) and tests == centres*roots[k] and centres >= 1
        if r == 0:
            assert centres == 1
    total = sum(r[-1] for r in replay)
    assert [int(r[2]) for r in rows if r[:2] == ["independent","replay"]] == [total]
    assert total == expected
    return total


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--counts-only", action="store_true", help="omit graph construction")
    args = parser.parse_args()
    roots = counts()
    if not args.counts_only:
        inputs, _ = verified_inputs(None)
        with TemporaryDirectory(prefix="math-lean-codex-8e3d-rooted-") as path:
            for name in ("CosetCover", "OrbitCover"):
                run(Path(path), name, inputs[name+".cpp"], roots)
