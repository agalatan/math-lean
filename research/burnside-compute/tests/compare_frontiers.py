"""Compare linear search rankings on known identities (codex-8e3d, #837).

Run from a full checkout with a release build. This is a fixed-budget
experiment, not a pass/fail test of a heuristic's success rate.
"""
import argparse
from pathlib import Path
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parents[1]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("bbeam", type=Path)
    parser.add_argument("--count", type=int, default=24)
    parser.add_argument("--beam", type=int, default=16)
    parser.add_argument("--steps", type=int, default=6)
    args = parser.parse_args()
    corpus = (HERE.parent / "burnside-5/data/Products.txt").read_text().splitlines()
    if not 1 <= args.count <= len(corpus):
        parser.error("count outside the corpus")
    solved = [set(), set()]
    raised_depth = []
    seconds = [0.0, 0.0]
    for i, line in enumerate(corpus[:args.count], 1):
        w = line.split()[0]
        k = len(w)//2
        endpoints = ["--lhs", w[:k], "--rhs", w[k:][::-1].swapcase()]
        cmd = [args.bbeam.resolve(), "--mode", "bidir-eq", "--threads", "1",
               "--class", "3", "--beam", str(args.beam), "--steps", str(args.steps),
               "--maxlen", "48", "--zeta", "0", *endpoints]
        # A known identity can require a central coordinate outside the
        # length-five span. Retry both rankings at six in that case.
        depth = None
        for j in (i % 2, 1 - i % 2):
            for p in ([5, 6] if depth is None else [depth]):
                start = time.monotonic()
                result = subprocess.run(cmd + ["--max-trie-p", str(p)] + (["--pair-guide"] if j else []),
                                        capture_output=True)
                if (depth is None and p == 5 and result.returncode == 2
                        and b"Central33 span obstruction" in result.stderr):
                    raised_depth.append(i)
                    continue
                depth = p
                seconds[j] += time.monotonic() - start
                break
            if result.returncode == 1 and b"finished after" in result.stderr:
                continue
            if result.returncode:
                raise RuntimeError(result.stderr.decode())
            subprocess.run([sys.executable, "-O", HERE / "verifier/verify_cert.py", *endpoints],
                           input=result.stdout, check=True, stdout=subprocess.DEVNULL)
            solved[j].add(i)
        print(i, "baseline", i in solved[0], "guided", i in solved[1], "depth", depth, flush=True)
    print("depth-six rows", raised_depth)
    for j, label in enumerate(["baseline", "guided"]):
        print(label, len(solved[j]), "verified,", round(seconds[j], 2), "solver seconds,",
              "unique rows", sorted(solved[j] - solved[1-j]))


if __name__ == "__main__":
    main()
