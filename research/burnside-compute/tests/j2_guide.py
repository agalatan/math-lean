#!/usr/bin/env python3
"""Compare retained J2 paths under stock and projected ranking. codex-8e3d, #861.

Offline, one thread, use a build with --light-meet. Parse only the fresh local layer journals
from this invocation. This experiment makes no claim about other widths,
caps, tie orders or actual word equality.
"""
import argparse
from functools import lru_cache
import json
from pathlib import Path
import struct
import subprocess
import tempfile

from j2_contacts import J, P, Q, T, check, theta

# Full seed coordinates and 23-slot targets. j2_alignment.py checks the
# targets independently, and both inputs share the last ten coordinates.
CASES = [(P, "020134130212424241244204401413100", "10221411301002322011102"),
         (Q, "120302011012124141334114401413100", "00220440001403011211043")]
LEFT = "244111212322324341100024401413100"


def vec(s):
    return bytes(map(int, s))


def distance(goal):
    # Independent reference per query. Signed axes and either diagonal.
    @lru_cache(maxsize=16384)
    def compute(z):
        d = [(a - b) % 5 for a, b in zip(z[13:23], goal[-10:])]
        cost = (0, 1, 2, 2, 1)

        def block(indices, signs):
            return min(cost[i] + sum(cost[(d[j] - i*s) % 5] for j, s in zip(indices, signs))
                       for i in range(5))

        hi = (cost[d[2]] + cost[d[5]] + block([0, 1, 3, 4], [1]*4)
                + block([6, 7, 8, 9], [1, -1, 1, -1]))
        if len(goal) == 10:
            return hi
        return 64*hi + 10*sum(cost[(a-b) % 5] for a, b in zip(z[:13], goal))
    return compute


def read_layers(journal, rows, right, goal, guided, save_pair):
    """Report separate maxima over active paths and overlap including stored siblings."""
    hist = [(0, 0, 0, vec(LEFT)), (1, 0, 0, vec(right))]
    active = [set(), set()]
    latest = [{vec(LEFT)[13:23]: 0}, {vec(right)[13:23]: 0}]
    full = [{vec(LEFT): (0, 0)}, {vec(right): (0, 1)}]
    turns = [None, None]
    metric = distance(vec(goal))
    best = [metric(hist[i][3]) for i in range(2)]
    peak5, peak_t = [0, 0], [0, 0]
    for step, row in enumerate(rows, 1):
        with (journal / f"layer-{step}").open("rb") as f:
            layer, first, end = struct.unpack("=iii", f.read(12))
            check((layer, first, end) == (step, len(hist), row["visited"]), "journal header")
            for _ in range(first, end):
                parent, rotation, n = struct.unpack("=iii", f.read(12))
                check(0 <= parent < first and 1 <= n <= 5, "invalid light turn")
                root = "".join("abAB"[c] for c in f.read(n))
                flip, _, _, _, z, _ = struct.unpack("=Biii33sQ", f.read(54))
                check(not flip and max(z) <= 4, "expected unfolded turn")
                # A cyclic run of three shortens in C5*C5.
                five = n == 5 and not any(c*3 in root+root for c in "abAB")
                side, count, exc, _ = hist[parent]
                latest[side][z[13:23]] = step
                full[side][z] = step, len(hist)
                hist.append((side, count + five, exc + (root in T), z))
                if save_pair:
                    turns.append((parent, rotation, root))
            for side, key in enumerate(("meet_front_a", "meet_front_b")):
                n, = struct.unpack("=i", f.read(4))
                ids = struct.unpack(f"={n}i", f.read(4*n))
                local = []
                for i in ids:
                    who, count, exc, z = hist[i]
                    check(first <= i < end and who == side, "wrong frontier")
                    active[side].add(z[13:23])
                    peak5[side] = max(peak5[side], count)
                    peak_t[side] = max(peak_t[side], exc)
                    local.append(metric(z))
                if guided:
                    check(row.get(key) == min(local, default=None), (step, key))
                best[side] = min([best[side]] + local)
            check(len(f.read()) == 32, "journal footer")
    def path(i):
        steps = []
        while i >= 2:
            i, rotation, root = turns[i]
            steps.append((rotation, root))
        return steps[::-1]

    overlaps = latest[0].keys() & latest[1].keys()
    common = full[0].keys() & full[1].keys()
    deep = [z for z in common if full[0][z][0] + full[1][z][0] >= 42]
    if save_pair:
        for z in sorted(deep):
            save_pair("".join(map(str, z)), [path(arm[z][1]) for arm in full])

    return dict(front_min=best, peak_five=peak5, peak_T=peak_t, visited=len(hist),
                common_front=len(active[0] & active[1]), common_stored=len(overlaps),
                common_at_42=sum(latest[0][z]+latest[1][z] >= 42 for z in overlaps),
                common_33=len(common), common_33_at_42=len(deep))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--caps", type=int, nargs="+", default=[86, 142, 174])
    parser.add_argument("--steps", type=int, default=18)
    parser.add_argument("--beam", type=int, default=96)
    parser.add_argument("--full", action="store_true", help="also try all 23 slots")
    parser.add_argument("--trace", type=Path, help="write matched-coordinate paths to a fresh JSONL file")
    args = parser.parse_args()
    binary = args.binary.resolve()
    check(subprocess.check_output([binary, "--version"], text=True).strip() == "bbeam-v12",
          "expected bbeam-v12")
    check({theta(x) for x in T} == T, "exceptional types")
    traces = []
    for number, (rhs, right, target) in enumerate(CASES, 1):
        goal = target[13:]
        metric = distance(vec(goal))
        check((metric(vec(LEFT)), metric(vec(right))) == ((6, 7) if number == 1 else (7, 7)),
              "wrong guide")
        check(distance(vec(LEFT[13:23]))(vec(right)) == 7, "direct distance")
        for cap in args.caps:
            for guide in [None, goal] + ([target] if args.full else []):
                with tempfile.TemporaryDirectory() as d:
                    journal, log = Path(d)/"save", Path(d)/"trace"
                    cmd = [binary, "--word", J, "--word-b", rhs, "--mode", "bidir-conj",
                           "--class", "3", "--light-only", "--steps", str(args.steps), "--threads", "1",
                           "--beam", str(args.beam), "--maxlen", str(cap), "--checkpoint", journal,
                           "--telemetry", log]
                    if guide:
                        cmd += ["--light-meet", guide]
                    run = subprocess.run(cmd, capture_output=True, text=True)
                    if run.returncode == 0:
                        print(run.stdout, flush=True)
                        raise RuntimeError(f"replay candidate for Y{number} before interpreting")
                    check(run.returncode == 1, run.stderr)
                    rows = [json.loads(r) for r in log.read_text().splitlines()]
                    check(rows[-1]["status"] == "FINISHED_NO_HIT", "incomplete trial")
                    steps = [r for r in rows if r["status"] == "RUNNING"]
                    check(len(steps) == args.steps, len(steps))
                    info = dict(Y=number, cap=cap, layers=args.steps, beam=args.beam, guide=guide)
                    def save(z, paths):
                        traces.append(dict(**info, z=z, paths=paths))
                    result = read_layers(journal, steps, right, guide or goal, bool(guide),
                                         save if args.trace else None)
                    print(json.dumps(dict(**info, seconds=rows[-1]["elapsed_s"], **result)), flush=True)
    if args.trace:
        with args.trace.open("x") as f:
            for record in traces:
                print(json.dumps(record, separators=(",", ":")), file=f)


if __name__ == "__main__":
    main()
