"""Resume real bbeam searches across fresh processes (codex-8e3d, #851)."""
import fcntl
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
import time
import unittest

from compare_excursions import measure

ROOT = Path(__file__).resolve().parents[1]
J2 = "aabABABaBBabAbABababABBABaBabAABabbabAbbAB"


def metrics(rows):
    # Exclude process-specific names, wall time and checkpoint diagnostics.
    keys = ("mode", "metric", "step", "status", "max_steps", "beam", "threads",
            "start_len", "min_len", "cur_len", "max_len", "min_fox", "visited",
            "meet_len", "beam_peak", "goal_len", "goal_metric", "frontier_size",
            "c5_classes", "c5_seed", "balanced_min", "balanced_max")
    return [tuple(row.get(k) for k in keys) for row in rows]


class TestResume(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        supplied = os.environ.get("BURNSIDE_TEST_BIN")
        if supplied:
            cls.exe = Path(supplied).resolve() / "bbeam"
        else:
            tmp = tempfile.TemporaryDirectory()
            cls.addClassCleanup(tmp.cleanup)
            cls.exe = Path(tmp.name).resolve() / "bbeam"
            subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-O3", "-pthread",
                            ROOT / "engine/bbeam.cpp", "-o", cls.exe], check=True)

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name)

    def invoke(self, args, expected):
        p = subprocess.run([self.exe, *args], cwd=self.work, capture_output=True, timeout=60)
        self.assertEqual(p.returncode, expected, (args, p.stdout, p.stderr))
        if expected:
            self.assertEqual(p.stdout, b"")
        return p

    def trace(self, name):
        rows = [json.loads(s) for s in (self.work / name).read_bytes().splitlines()]
        self.assertTrue(rows)
        self.assertTrue(all(r["job"] == name for r in rows))
        return rows

    def kill_after_layer(self, args):
        # Block this child's first cyclic progress message on a full pipe.
        # The checkpoint and telemetry have already been committed by then.
        # This avoids racing a short run or assuming any particular CPU speed.
        rd, wr = os.pipe()
        try:
            os.set_blocking(wr, False)
            for block in (b"x" * 4096, b"x"):
                try:
                    while True:
                        os.write(wr, block)
                except BlockingIOError:
                    pass
            os.set_blocking(wr, True)
            log = self.work / "first"
            with subprocess.Popen([self.exe, *args], cwd=self.work,
                                  stdout=subprocess.PIPE, stderr=wr) as child:
                try:
                    deadline = time.monotonic() + 60
                    while not (log.exists() and log.read_bytes().endswith(b"\n")):
                        self.assertIsNone(child.poll(), "exited before checkpoint")
                        self.assertLess(time.monotonic(), deadline, "missing layer telemetry")
                        time.sleep(0.01)
                finally:
                    child.kill()
                    output, _ = child.communicate(timeout=10)
                self.assertEqual(child.returncode, -signal.SIGKILL)
                self.assertEqual(output, b"")
        finally:
            os.close(wr)
            os.close(rd)

    def compare(self, options, cut, targets=None, *, kill=False):
        # One thread fixes the admission order. Each attempt writes a fresh log.
        args = ["--class", "3", "--threads", "1", *options]
        code = 0 if targets else 1
        ref = self.invoke([*args, "--name", "ref", "--telemetry", "ref"], code)
        first = [*args, "--name", "first", "--telemetry", "first", "--checkpoint", "save"]
        if kill:
            self.kill_after_layer(first)
        else:
            pause = self.invoke([*first, "--pause-after", str(cut)], 3)
            self.assertIn(b"PAUSED", pause.stderr)
        prefix = self.trace("first")
        self.assertEqual(prefix[-1]["step"], cut)
        self.assertEqual(prefix[-1]["status"], "RUNNING" if kill else "PAUSED")
        prefix[-1]["status"] = "RUNNING"

        resumed = self.invoke([*args, "--resume", "save", "--name", "second", "--telemetry", "second"], code)
        suffix = self.trace("second")
        self.assertTrue(all(r["resume_step"] == cut for r in suffix))
        self.assertTrue(all(r["resume_visited"] == prefix[-1]["visited"] for r in suffix))
        self.assertTrue(all(r["search_elapsed_s"] >= r["elapsed_s"] for r in suffix))
        self.assertEqual(suffix[0]["step"], cut + 1)
        self.assertEqual(suffix[-1]["status"], "SOLVED" if targets else "FINISHED_NO_HIT")
        self.assertEqual(metrics(prefix + suffix), metrics(self.trace("ref")))
        self.assertEqual(resumed.stdout, ref.stdout)
        if targets:
            replay = subprocess.run([sys.executable, "-BO", ROOT / "verifier/verify_cert.py", *targets],
                                    input=resumed.stdout, capture_output=True, cwd=self.work, timeout=30)
            self.assertEqual(replay.returncode, 0, replay.stderr)
            self.assertIn(b"ACCEPTED", replay.stdout)

    def test_j2_excursion(self):
        # Pause at the end of the climb. A miss at these limits is inconclusive.
        self.compare(["--word", J2, "--excursion", "--beam", "16", "--steps", "6",
                      "--maxlen", "70"], 2)
        self.assertEqual(self.trace("ref")[-1]["goal_metric"], "letters")

    def test_long_scores_resume_and_replay(self):
        # Two long fifths. The seed and both possible intermediates exceed 256.
        u = "abaababbaabbbababaabbabbbaa" * 2 + "a"
        v = "bbabbaabaabbbbabaaababaaabab" * 2 + "b"
        word = u * 5 + v * 5
        self.assertEqual(len(word), 560)
        self.compare(["--word", word, "--beam", "4", "--steps", "2",
                      "--no-mirror", "--zeta", "0", "--maxlen", "560"], 1, ["--target", word])
        self.assertGreater(self.trace("first")[0]["min_len"], 256)

    def test_j2_balanced_excursion(self):
        opts = ["--word", J2, "--beam", "16", "--steps", "6", "--maxlen", "70"]
        self.compare([*opts, "--balanced-excursion"], 2)
        # Replay the resumed frontiers with a separate triple-rewrite algorithm.
        self.assertGreater(measure(self.work / "save", J2, self.trace("ref")), 0)
        for row in self.trace("ref"):
            self.assertEqual(row["goal_metric"], "balanced-diverse-v1")
            self.assertLessEqual(1, row["c5_classes"])
            self.assertLessEqual(row["c5_classes"], row["frontier_size"])
            self.assertLessEqual(row["frontier_size"], 16)
            self.assertLessEqual(row["c5_seed"], row["frontier_size"])
            self.assertLessEqual(row["balanced_min"], row["cur_len"])
            self.assertLessEqual(row["balanced_min"], row["balanced_max"])
            self.assertLessEqual(row["balanced_max"], row["beam_peak"])
        args = ["--class", "3", "--threads", "1", *opts]
        self.invoke([*args, "--excursion", "--resume", "save"], 2)
        self.invoke([*args, "--excursion", "--balanced-excursion"], 2)
        self.invoke([*args, "--balanced-excursion", "--mode", "bidir-conj"], 2)

    def test_balanced_replays_original_word(self):
        opts = ["--class", "3", "--threads", "1", "--word", "ab" * 5,
                "--balanced-excursion", "--beam", "16", "--steps", "4", "--maxlen", "40"]
        proof = self.invoke(opts, 0).stdout
        for word, valid in (("ab" * 5, True), (J2, False)):
            replay = subprocess.run([sys.executable, "-BO", ROOT / "verifier/verify_cert.py",
                                     "--target", word], input=proof, capture_output=True, timeout=30)
            self.assertEqual(replay.returncode == 0, valid, replay.stderr)

    def test_partial_writes_damage_and_contention(self):
        opts = ["--word", J2, "--beam", "8", "--steps", "4", "--maxlen", "68",
                "--threads", "1", "--class", "3"]
        self.invoke([*opts, "--checkpoint", "saved", "--pause-after", "2"], 3)
        path = self.work / "saved"
        restart = [*opts, "--resume", "saved"]
        lock = os.open(path, os.O_RDONLY)
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
            self.invoke(restart, 2)
        finally:
            os.close(lock)
        self.invoke([*restart, "--checkpoint", "another"], 2)
        self.invoke([*restart, "--telemetry", "saved/layer-1"], 2)
        # A dangling symlink evades a canonical-path check before commit.
        (self.work / "log-link").symlink_to("future/CURRENT")
        self.invoke([*opts, "--checkpoint", "future", "--telemetry", "log-link"], 2)
        self.assertFalse((self.work / "future" / "CURRENT").exists())
        (self.work / "next-link").symlink_to("saved/layer-3")
        self.invoke([*restart, "--telemetry", "next-link"], 2)
        self.assertFalse((path / "layer-3").exists())
        self.invoke([*opts, "--pause-after", "2"], 2)
        self.invoke([*restart, "--pause-after", "2"], 2)
        for name in ("CURRENT", "layer-1", "layer-2"):
            file = path / name
            data = file.read_bytes()
            for bad in (data[:-1], data + b"x", data[:-1] + bytes([data[-1] ^ 1])):
                with self.subTest(name=name, length=len(bad)):
                    file.write_bytes(bad)
                    self.invoke(restart, 2)
                    self.assertFalse((path / "layer-3").exists())
            file.write_bytes(data)
        # A crash can leave debris before a rename, or a full new layer
        # whose marker was never committed. Neither can advance the cursor.
        (path / ".part-leftover").write_bytes(b"partial")
        (path / "layer-3").write_bytes(b"uncommitted")
        self.invoke([*restart, "--telemetry", "log", "--name", "log"], 1)
        self.assertEqual(self.trace("log")[0]["step"], 3)
        self.invoke([*restart, "--telemetry", "done", "--name", "done"], 1)
        self.assertEqual(metrics(self.trace("done")), metrics(self.trace("log")[-1:]))

    def test_reflected_joins_and_tails(self):
        u, v = "ababABB" * 10, "AABabab" * 10
        ends = ["--lhs", u, "--rhs", v]
        self.compare(["--mode", "bidir-eq", *ends, "--beam", "4", "--steps", "2",
                      "--maxlen", "70", "--pair-guide", "--tail-prune",
                      "--brick-profile", "compact33"], 1, ends)

    def test_forward_mirror_across_restart(self):
        # A phi(w) A, with phi(a)=A. The anchor shifts the cut from 1 to 0.
        ends = ["--lhs", "A" + "AAbbab" * 10, "--rhs", "aabbAb" * 10 + "A"]
        opts = ["--mode", "bidir-eq", *ends, "--beam", "16", "--steps", "2",
                "--maxlen", "61", "--brick-profile", "compact33", "--tail-prune"]
        self.compare([*opts, "--forward-mirror"], 1, ends)
        self.assertTrue(all(r["forward_mirror"] for r in self.trace("ref")))
        run = ["--threads", "1", "--class", "3", *opts]
        self.invoke(run, 1)
        self.invoke([*run, "--resume", "save"], 2)
        self.invoke([*run, "--forward-mirror", "--no-mirror"], 2)
        self.invoke(["--word", J2, "--forward-mirror"], 2)

    def test_forward_mirror_mixed_endpoints(self):
        # Delete (ba)^5. The same leaf supplies literal AAA and balanced aa.
        # The forward map exchanges these, so only one path needs a second turn.
        ends = ["--lhs", "AAAbababababa", "--rhs", "aabAbAbAbAbA"]
        run = ["--threads", "1", "--class", "3", "--mode", "bidir-eq", *ends,
               "--beam", "16", "--maxlen", "20", "--forward-mirror"]
        for flags in ([], ["--tail-prune"]):
            with self.subTest(flags=flags):
                self.invoke([*run, *flags, "--steps", "1"], 1)
                cert = self.invoke([*run, *flags, "--steps", "2"], 0).stdout
                paths = cert.split(b"[PATH RHS]")
                self.assertEqual(sorted(p.count(b"LinearTurn ") for p in paths), [1, 2])
                replay = subprocess.run(
                    [sys.executable, "-BO", ROOT / "verifier/verify_cert.py", *ends],
                    input=cert, capture_output=True, timeout=30)
                self.assertEqual(replay.returncode, 0, replay.stderr)
                self.assertIn(b"ACCEPTED", replay.stdout)

    def test_forward_mirror_unanchored(self):
        ends = ["--lhs", "B" + "AAbbab" * 5, "--rhs", "B" + "aabbAb" * 5]
        run = ["--threads", "1", "--class", "3", "--mode", "bidir-eq", *ends,
               "--steps", "1", "--beam", "16", "--maxlen", "31",
               "--brick-profile", "compact33", "--tail-prune"]
        self.invoke(run, 1)
        cert = self.invoke([*run, "--forward-mirror"], 0).stdout
        verifier = [sys.executable, "-BO", ROOT / "verifier/verify_cert.py", *ends]
        for bound, allowed in ((6, True), (5, False)):
            p = subprocess.run([*verifier, "--max-root-len", str(bound)], input=cert,
                               capture_output=True, timeout=30)
            self.assertEqual(p.returncode == 0, allowed, p.stderr)
            self.assertIn(b"ACCEPTED" if allowed else b"REJECTED", p.stdout + p.stderr)
        wrong = subprocess.run([*verifier[:-1], ends[-1] + "a"], input=cert,
                               capture_output=True, timeout=30)
        self.assertNotEqual(wrong.returncode, 0)
        self.assertIn(b"REJECTED", wrong.stdout + wrong.stderr)

    def test_j1_mirror_after_resume(self):
        j1 = "aabAABaBBabAbbABababABABaBabAbABabbabABBAB"
        self.compare(["--word", j1, "--beam", "512", "--steps", "32", "--maxlen", "56"],
                     12, ["--target", j1])

    def test_guided_linear_join(self):
        # Row 20 of burnside-5/data/Products.txt has a multistep two-sided proof.
        word = "aabAAbABabAAbAbABaBBabABabbababABab"
        k = len(word) // 2
        ends = ["--lhs", word[:k], "--rhs", word[k:][::-1].swapcase()]
        self.compare(["--mode", "bidir-eq", *ends, "--pair-guide", "--zeta", "0",
                      "--beam", "16", "--steps", "6", "--maxlen", "48"], 3, ends)

    def test_conjugacy_both_paths(self):
        # Both endpoints need two fifth deletions to reach the common ab.
        a, b = "a" * 11 + "b", "a" + "b" * 11
        self.compare(["--mode", "bidir-conj", "--word", a, "--word-b", b, "--light-only",
                      "--beam", "8", "--steps", "3", "--maxlen", "12"], 1,
                     ["--target", a, "--target-b", b])

    def test_sigkill_then_collapse(self):
        target = "a" * 15
        self.compare(["--word", target, "--light-only", "--no-mirror", "--beam", "4",
                      "--steps", "4", "--maxlen", "15"], 1, ["--target", target], kill=True)

    def test_resume_binds_endpoints_and_settings(self):
        args = ["--class", "3", "--threads", "1", "--beam", "16", "--steps", "4",
                "--maxlen", "64", "--word", J2, "--zeta", "0.5"]
        self.invoke([*args, "--checkpoint", "save", "--pause-after", "1"], 3)
        self.invoke([*args, "--checkpoint", "save"], 2)
        for flag, replacement in (("--word", "a" * 15), ("--steps", "5"), ("--zeta", "0.6"),
                                  ("--beam", "32"), ("--threads", "2"), ("--maxlen", "70")):
            with self.subTest(flag=flag):
                changed = args.copy()
                changed[changed.index(flag) + 1] = replacement
                self.invoke([*changed, "--resume", "save"], 2)
        # A resumed search can commit a further layer and pause again.
        self.invoke([*args, "--resume", "save", "--pause-after", "2",
                     "--name", "again", "--telemetry", "again"], 3)
        self.assertEqual([(r["resume_step"], r["step"], r["status"]) for r in self.trace("again")],
                         [(1, 2, "PAUSED")])
        self.invoke([*args, "--resume", "save", "--name", "last", "--telemetry", "last"], 1)
        self.assertEqual(self.trace("last")[0]["resume_step"], 2)


if __name__ == "__main__":
    unittest.main()
