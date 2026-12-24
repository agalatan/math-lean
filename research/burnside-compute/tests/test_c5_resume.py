"""Exercise C5 checkpoint recovery with the production solver (codex-2f29, #856)."""
import errno
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
import time
import unittest

ROOT = Path(__file__).resolve().parents[1]
VERIFY = ROOT / "verifier" / "verify_cert.py"
J1 = "aabAABaBBabAbbABababABABaBabAbABabbabABBAB"
J2 = "aabABABaBBabAbABababABBABaBabAABabbabAbbAB"
SOLVED = "SUCCESS-UNCONDITIONAL"
EXHAUSTED = "EXHAUSTED-UNCONDITIONAL-GRAPH"


def counts(row):
    return row["expanded"], row["states"]


class TestC5Resume(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        supplied = os.environ.get("BURNSIDE_TEST_BIN")
        if supplied:
            cls.c5 = Path(supplied).resolve() / "c5bfs"
        else:
            tmp = tempfile.TemporaryDirectory()
            cls.addClassCleanup(tmp.cleanup)
            cls.c5 = Path(tmp.name).resolve() / "c5bfs"
            subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-O3", "-pthread",
                            ROOT / "engine" / "c5bfs.cpp", "-o", cls.c5], check=True)

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name)
        self.save = self.work / "save"
        self.job()

    def job(self, word=J2, *, name="trial", cap=40, limit=650000):
        (self.work / "jobs").write_text(f"{name} {cap} {limit} {word}\n")

    def command(self, *args, threads=1, exact=True):
        cmd = [self.c5, "--jobs", "jobs", "--threads", str(threads)]
        if exact:
            cmd.append("--exact-p")
        return [*cmd, *args]

    def invoke(self, cmd, code=0):
        proc = subprocess.run(cmd, text=True, capture_output=True, cwd=self.work, timeout=30)
        self.assertEqual(proc.returncode, code, (cmd, proc.stdout, proc.stderr))
        return proc

    def records(self, label):
        return [json.loads(line) for line in (self.work / (label + ".jsonl")).read_text().splitlines()]

    def search(self, label, status, *args, previous=None, threads=1):
        proof = self.work / (label + ".cert")
        cmd = self.command(*args, "--telemetry", label + ".jsonl", "--emit-cert", proof, threads=threads)
        run = self.invoke(cmd, 3 if status == "PAUSED" else 0)
        self.assertIn(status, run.stdout)
        rows = self.records(label)
        self.assertEqual(rows[-1]["status"], status)
        if status == "PAUSED":
            self.assertEqual(rows[-1]["checkpoint_expanded"], rows[-1]["expanded"])
        self.assertEqual(proof.exists(), status == SOLVED)
        for row in rows:
            if previous is not None:
                self.assertEqual((row["resume_expanded"], row["resume_states"]), counts(previous))
            self.assertLessEqual(row["expanded"], row["states"])
        return rows[-1]

    def test_j1_two_pauses_restore_identical_proof(self):
        self.job(J1)
        fresh = self.search("fresh", SOLVED)
        self.assertEqual(counts(fresh), (527, 10434))
        first = self.search("one", "PAUSED", "--checkpoint", "save",
                            "--checkpoint-every", "41", "--pause-after", "297")
        second = self.search("two", "PAUSED", "--resume", "save",
                             "--pause-after", "400", previous=first)
        # An absolute threshold can overshoot by at most one batch minus one.
        self.assertIn(first["expanded"], range(297, 297 + 8))
        self.assertIn(second["expanded"], range(400, 400 + 8))
        # Pausing includes final write time in the log. Use an earlier sample.
        running = next(r for r in self.records("one") if r["status"] == "RUNNING")
        self.assertGreater(second["search_elapsed_s"], running["search_elapsed_s"])
        end = self.search("end", SOLVED, "--resume", "save", previous=second)
        self.assertEqual(counts(end), counts(fresh))
        self.assertEqual((self.work / "fresh.cert").read_bytes(), (self.work / "end.cert").read_bytes())
        replay = self.invoke([sys.executable, "-O", VERIFY, "--c5-target", J1, "end.cert"])
        self.assertIn("ACCEPTED", replay.stdout)

    def test_j2_parallel_exhaustion(self):
        fresh = self.search("fresh", EXHAUSTED, threads=2)
        self.assertEqual(counts(fresh), (329, 329))
        paused = self.search("pause", "PAUSED", "--checkpoint", "save", "--pause-after", "100", threads=2)
        end = self.search("end", EXHAUSTED, "--resume", "save", previous=paused, threads=2)
        self.assertEqual(counts(end), counts(fresh))

    def test_raise_limit_replays_incomplete_batch(self):
        # The 2048-state cap interrupts a batch on the way to the J1 proof.
        self.job(J1, limit=2048)
        limit = self.search("limited", "LIMIT", "--checkpoint", "save", "--checkpoint-every", "64")
        self.assertLess(limit["checkpoint_expanded"], limit["expanded"])
        self.job(J1)
        end = self.search("end", SOLVED, "--resume", "save")
        self.assertGreater(end["resume_expanded"], 0)
        self.assertEqual(end["resume_expanded"], limit["checkpoint_expanded"])
        self.assertLessEqual(end["resume_states"], 2048)
        self.assertEqual(counts(end), (527, 10434))
        self.invoke([sys.executable, "-O", VERIFY, "--c5-target", J1, "end.cert"])

    def test_live_lock_and_sigkill_recovery(self):
        self.job(J1)
        cmd = self.command("--checkpoint", "save", "--checkpoint-every", "8")
        with subprocess.Popen(cmd, cwd=self.work, stdout=subprocess.PIPE, stderr=subprocess.PIPE) as proc:
            try:
                # The second part implies the first was committed, even if the
                # second rename of CURRENT is still in flight at SIGKILL.
                deadline = time.monotonic() + 20
                while not (self.save / "part-2.bin").exists():
                    if proc.poll() is not None:
                        self.fail(proc.communicate())
                    self.assertLess(time.monotonic(), deadline, "waiting for periodic checkpoint")
                    time.sleep(0.001)
                proc.send_signal(signal.SIGSTOP)
                contender = self.invoke(self.command("--resume", "save"), code=2)
                self.assertIn("busy", contender.stderr)
            finally:
                proc.kill()
                proc.wait(timeout=10)
            self.assertEqual(proc.returncode, -signal.SIGKILL)
        end = self.search("end", SOLVED, "--resume", "save")
        self.assertGreater(end["resume_expanded"], 0)
        fresh = self.search("fresh", SOLVED)
        self.assertEqual(counts(end), counts(fresh))
        self.assertEqual((self.work / "end.cert").read_bytes(), (self.work / "fresh.cert").read_bytes())

    def test_limit_then_compare_all_committed_states(self):
        # Match the first standalone J2 job on mega. The old limit falls
        # inside a batch, so replay must include the complete final batch.
        self.job(cap=50, limit=250000)
        limited = self.search("limited", "LIMIT", "--checkpoint", "save", threads=2)
        self.assertEqual(counts(limited), (141, 250000))
        self.job(cap=50, limit=300000)
        end = self.search("end", "LIMIT", "--resume", "save", threads=2)
        ref = self.search("ref", "LIMIT", "--checkpoint", "ref", threads=2)
        self.assertEqual(counts(end), counts(ref))
        self.assertEqual(end["resume_expanded"], limited["checkpoint_expanded"])
        self.assertLess(end["resume_states"], 250000)
        self.assertEqual(end["checkpoint_expanded"], ref["checkpoint_expanded"])

        def payload(d):
            # Discard three uint32 counters and the uint64 block checksum.
            files = sorted((self.work / d).glob("part-*.bin"), key=lambda p: int(p.stem.split("-")[1]))
            self.assertTrue(files)
            return b"".join(p.read_bytes()[12:-8] for p in files)

        self.assertEqual(payload("save"), payload("ref"))

    def test_prior_proof_wins_publication_race(self):
        self.job(J1)
        cmd = self.command("--checkpoint", "save", "--checkpoint-every", "8",
                           "--emit-cert", "winner.cert", "--telemetry", "attempt.jsonl")
        dest = self.work / "winner.cert"
        with subprocess.Popen(cmd, cwd=self.work, stdout=subprocess.PIPE, stderr=subprocess.PIPE) as proc:
            try:
                # Another attempt publishes after validation but before the win.
                deadline = time.monotonic() + 20
                while not (self.save / "part-1.bin").exists():
                    if proc.poll() is not None:
                        self.fail(proc.communicate())
                    self.assertLess(time.monotonic(), deadline)
                    time.sleep(0.001)
                with dest.open("xb") as file:
                    file.write(b"existing proof")
                out, err = proc.communicate(timeout=30)
                self.assertEqual(proc.returncode, 2, (out, err))
                self.assertIn(b"failed to finalize", err)
                self.assertNotIn(b"SUCCESS", out)
                self.assertNotIn("SUCCESS", (self.work / "attempt.jsonl").read_text())
                self.assertEqual(dest.read_bytes(), b"existing proof")
            finally:
                if proc.poll() is None:
                    proc.kill()
                    proc.wait(timeout=10)

    def test_external_terminal_and_completed_queue(self):
        self.job("ab"*20, cap=42, limit=2)
        self.search("sink", SOLVED, "--checkpoint", "sink-save", "--pause-after", "1")
        self.invoke([sys.executable, "-O", VERIFY, "--c5-target", "ab"*20, "sink.cert"])
        self.job()
        done = self.search("done", EXHAUSTED, "--checkpoint", "save", "--pause-after", "329")
        again = self.search("again", EXHAUSTED, "--resume", "save", previous=done)
        self.assertEqual(counts(done), counts(again))

    def test_telemetry_race_preserves_other_output(self):
        # A FIFO pauses input after path validation. Publish an unrelated
        # file before allowing this process to write its first report.
        job = self.work / "jobs"
        original = job.read_bytes()
        job.unlink()
        os.mkfifo(job)
        path = self.work / "new"
        cmd = self.command("--checkpoint", "save", "--telemetry", path)
        with subprocess.Popen(cmd, cwd=self.work, stdout=subprocess.PIPE, stderr=subprocess.PIPE) as proc:
            try:
                deadline = time.monotonic() + 10
                while True:
                    try:
                        fd = os.open(job, os.O_WRONLY | os.O_NONBLOCK)
                        break
                    except OSError as err:
                        if err.errno != errno.ENXIO or proc.poll() is not None or time.monotonic() > deadline:
                            raise
                        time.sleep(0.005)
                with os.fdopen(fd, "wb") as stream:
                    path.write_bytes(b"other proof")
                    stream.write(original)
                out, err = proc.communicate(timeout=30)
                self.assertEqual(proc.returncode, 2, (out, err))
                self.assertIn(b"fresh telemetry", err)
                self.assertEqual(path.read_bytes(), b"other proof")
            finally:
                if proc.poll() is None:
                    proc.kill()
                    proc.wait(timeout=10)

    def test_older_marker_ignores_an_uncommitted_part(self):
        first = self.search("first", "PAUSED", "--checkpoint", "save", "--pause-after", "30")
        marker = self.save / "CURRENT"
        before = marker.read_bytes()
        self.search("second", "PAUSED", "--resume", "save", "--pause-after", "60")
        # Model interruption after publishing the next part, before CURRENT.
        marker.write_bytes(before)
        end = self.search("end", EXHAUSTED, "--resume", "save", previous=first)
        self.assertEqual(counts(end), (329, 329))

    def snapshot(self):
        files = [self.save / "CURRENT", *self.save.glob("part-*.bin")]
        return {p: p.read_bytes() for p in files}

    def test_reject_damaged_checkpoint(self):
        self.search("pause", "PAUSED", "--checkpoint", "save",
                    "--checkpoint-every", "8", "--pause-after", "40")
        saved = self.snapshot()
        parts = sorted(self.save.glob("part-*.bin"), key=lambda p: int(p.stem.split("-")[1]))
        self.assertGreater(len(parts), 1)
        for path in (self.save / "CURRENT", parts[0], parts[-1]):
            data = saved[path]
            i = len(data) // 2
            flipped = data[:i] + bytes([data[i] ^ 1]) + data[i+1:]
            for kind, modified in (("missing", None), ("truncated", data[:i]), ("bit flip", flipped)):
                with self.subTest(path=path.name, kind=kind):
                    try:
                        if modified is None:
                            path.unlink()
                        else:
                            path.write_bytes(modified)
                        self.invoke(self.command("--resume", "save"), code=2)
                    finally:
                        path.write_bytes(data)
                    self.assertEqual(self.snapshot(), saved)
        self.search("end", EXHAUSTED, "--resume", "save")

    def test_reject_incompatible_resume(self):
        pause = self.search("pause", "PAUSED", "--checkpoint", "save", "--pause-after", "40")
        saved = self.snapshot()
        # Rotating the word preserves its canonical form but changes the job.
        for changes in (dict(name="other"), dict(word=J2[1:] + J2[0]), dict(cap=42), dict(limit=649999)):
            with self.subTest(changes=changes):
                self.job(**changes)
                self.invoke(self.command("--resume", "save"), code=2)
        self.job()
        for cmd in (self.command("--resume", "save", exact=False),
                    self.command("--resume", "save", threads=2),
                    self.command("--resume", "save", "--pause-after", str(pause["expanded"])),
                    self.command("--checkpoint", "save")):
            with self.subTest(cmd=cmd):
                self.invoke(cmd, code=2)
        self.assertEqual(self.snapshot(), saved)

    def test_reject_aliases_and_existing_outputs(self):
        self.search("pause", "PAUSED", "--checkpoint", "save", "--pause-after", "40")
        saved = self.snapshot()
        (self.work / "alias").symlink_to(self.save, target_is_directory=True)
        old = self.work / "old"
        old.write_bytes(b"keep")
        for flag in ("--telemetry", "--emit-cert"):
            for path in ("old", "save/CURRENT", "save/part-1.bin", "alias/new"):
                with self.subTest(flag=flag, path=path):
                    self.invoke(self.command("--resume", "save", flag, path), code=2)
                    self.assertEqual(old.read_bytes(), b"keep")
                    self.assertEqual(self.snapshot(), saved)
                    self.assertFalse((self.save / "new").exists())
        self.invoke(self.command("--resume", "save", "--telemetry", "file", "--emit-cert", "./file"), code=2)
        self.assertFalse((self.work / "file").exists())
        # A second link to a journal block also prevents an ordinary resume.
        os.link(self.save / "CURRENT", self.work / "link")
        self.invoke(self.command("--resume", "save"), code=2)
        (self.work / "link").unlink()
        self.search("end", EXHAUSTED, "--resume", "save")

    def test_reject_invalid_options_and_job_lists(self):
        for flags in (("--resume", "missing"), ("--pause-after", "1"), ("--checkpoint-every", "1"),
                      ("--checkpoint", "save", "--resume", "save"),
                      ("--checkpoint", "save", "--checkpoint-every", "0"),
                      ("--checkpoint", "save", "--pause-after", "4junk"),
                      ("--checkpoint", "save", "--mode", "conditional", "--m", "5")):
            with self.subTest(flags=flags):
                self.invoke(self.command(*flags), code=2)
        (self.work / "jobs").write_text(f"one 40 400 {J2}\ntwo 40 400 {J1}\n")
        self.invoke(self.command("--checkpoint", "multi"), code=2)


if __name__ == "__main__":
    unittest.main()
