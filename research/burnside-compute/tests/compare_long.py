"""Compare single-thread bbeam runs on long HWW relators (#887, codex-2f29)."""
import argparse
import json
from pathlib import Path
import resource
import statistics
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "finiteness"))
from hww_dag import build_hww_generators_dag
from target_net import HWWCollector, comm_w, cyc_red, inv_w

LENGTHS = {"23_1": 1104, "25_1": 1184, "28_2": 1184, "31_2": 2378,
           "29_1": 2512, "26_1": 3576, "11_1": 3752}


def targets(rows):
    hww = HWWCollector()
    _, words, _ = build_hww_generators_dag(hww)
    for row in rows:
        j, i = map(int, row.split("_"))
        tail = "".join(words[k] for k in hww.rel[j][i])
        word = cyc_red(comm_w(words[j], words[i]) + inv_w(tail))
        if len(word) != LENGTHS[row]:
            raise ValueError(f"{row}: unexpected cyclic length {len(word)}")
        yield row, word


def cpu():
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    return usage.ru_utime + usage.ru_stime


def run(exe, word, args):
    with tempfile.TemporaryDirectory() as work:
        journal, trace = Path(work) / "journal", Path(work) / "trace"
        cmd = [exe, "--threads", "1", "--class", "4", "--mode", "collapse", "--word", word,
               "--beam", str(args.beam), "--steps", str(args.steps), "--maxlen", str(len(word)+60),
               "--max-trie-p", "5", "--brick-profile", "stock", "--checkpoint", journal,
               "--telemetry", trace]
        before = cpu()
        result = subprocess.run(cmd, capture_output=True, cwd=work)
        seconds = cpu() - before
        if result.returncode not in (0, 1):
            raise RuntimeError(result.stderr.decode())
        rows = [json.loads(line) for line in trace.read_bytes().splitlines()]
        status = "SOLVED" if result.returncode == 0 else "FINISHED_NO_HIT"
        if not rows or rows[-1]["status"] != status or rows[0]["start_len"] != len(word):
            raise ValueError("unexpected terminal record or seed length")
        if result.returncode == 0:
            subprocess.run([sys.executable, "-BO", ROOT / "verifier" / "verify_cert.py", "--target", word],
                           input=result.stdout, check=True)
            print(result.stdout.decode(), flush=True)
        elapsed = sum(row.pop("step_s") for row in rows)
        for row in rows:
            del row["elapsed_s"], row["search_elapsed_s"]
        # In layers-1 only the elapsed double and chained uint64 checksum
        # vary by time. Compare all turns, hashes, frontier IDs and counters.
        layers = []
        for step, row in enumerate(rows[:-1], 1):
            data = (journal / f"layer-{step}").read_bytes()
            if row["step"] != step or row["status"] != "RUNNING" or len(data) < 52:
                raise ValueError(f"invalid layer {step}")
            layers.append(data[:-16])
        return (rows, layers, result.stdout), (seconds, elapsed)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--rows", nargs="+", choices=LENGTHS, default=["23_1"])
    parser.add_argument("--trials", type=int, default=1)
    parser.add_argument("--steps", type=int, default=1)
    parser.add_argument("--beam", type=int, default=32)
    args = parser.parse_args()
    if min(args.trials, args.steps, args.beam) < 1:
        parser.error("trials, steps and beam must be positive")
    binaries = [args.baseline.resolve(), args.candidate.resolve()]
    for row, word in targets(args.rows):
        reference, timings = None, [[], []]
        for trial in range(args.trials):
            for i in ((0, 1) if trial % 2 == 0 else (1, 0)):
                evidence, times = run(binaries[i], word, args)
                if reference is None:
                    reference = evidence
                if evidence != reference:
                    raise ValueError(f"{row}: trial {trial+1} {binaries[i]} differs from first baseline")
                timings[i].append(times)
        final = reference[0][-1]
        print(row, len(word), final["status"], "visited", final["visited"], flush=True)
        # Process CPU includes startup. The sum of step wall times excludes
        # initialization and journal publication. Neither counts input generation.
        for k, label in enumerate(("process_cpu_s", "step_wall_s")):
            old, new = (statistics.median(t[k] for t in runs) for runs in timings)
            print(f"  {label} median {old:.6f} -> {new:.6f} ({old/new:.2f}x)", flush=True)


if __name__ == "__main__":
    main()
