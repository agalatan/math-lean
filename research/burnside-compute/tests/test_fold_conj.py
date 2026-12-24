"""Independent first-layer counts and real folded certificates (codex-8e3d, #855)."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import j2_contacts as contact

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "fleet"))
import fleet


class FoldedConjugacy(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if "BURNSIDE_TEST_BIN" in os.environ:
            cls.bin = Path(os.environ["BURNSIDE_TEST_BIN"]).resolve() / "bbeam"
        else:
            tmp = tempfile.TemporaryDirectory()
            cls.addClassCleanup(tmp.cleanup)
            cls.bin = Path(tmp.name) / "bbeam"
            subprocess.run([os.environ.get("CXX", "c++"), "-O2", "-std=c++17", "-pthread",
                            ROOT / "engine/bbeam.cpp", "-o", cls.bin], check=True)

    def invoke(self, a, b, cap, fold=True, code=0):
        with tempfile.TemporaryDirectory() as d:
            log = Path(d) / "trace"
            cmd = [self.bin, "--mode", "bidir-conj", "--threads", "1", "--class", "3",
                   "--beam", "1024", "--maxlen", str(cap), "--steps", "1", "--light-only",
                   "--word", a, "--word-b", b, "--telemetry", log]
            p = subprocess.run(cmd + (["--fold-conj"] if fold else []), text=True, capture_output=True)
            self.assertEqual(p.returncode, code, p.stderr)
            if code == 2:
                self.assertIn("--fold-conj", p.stderr)
                self.assertFalse(p.stdout)
                return
            return p.stdout, json.loads(log.read_text().splitlines()[-1])

    def test_exact_first_layers(self):
        contact.main()
        left = contact.layer(contact.J)
        for word in (contact.P, contact.Q):
            right = contact.layer(word)
            for cap in (76, 80, 86):
                for folded in (False, True):
                    with self.subTest(word=word, cap=cap, folded=folded):
                        expected = sum(contact.row(v, cap)[int(folded)] for v in (left, right))
                        _, end = self.invoke(contact.J, word, cap, folded, 1)
                        self.assertEqual(end.get("fold_conj", False), folded)
                        self.assertEqual(end["visited"], expected + 2)
                        self.assertEqual(end["status"], "FINISHED_NO_HIT")

    def test_opposite_orientations(self):
        # Without the dual lift the first turn on the right would be
        # (rotation 5, bA), ending on the wrong side of the theta orbit.
        a, b = "aBaBBABAb", "ababbbAbAbb"
        proof, end = self.invoke(a, b, 15)
        self.assertEqual(end["meet_len"], 11)
        check = [sys.executable, "-BO", ROOT / "verifier/verify_cert.py", "--target", a,
                 "--target-b", b, "--max-root-len", "2"]
        subprocess.run(check, input=proof, text=True, check=True, capture_output=True)
        wrong = proof.split("[PATH B]")[0] + ("[PATH B]\nStart (len 11): " + b +
                                             "\n  Turn 1: rot=5, mult by (bA)^-5 -> len 11\n")
        rejected = subprocess.run(check, input=wrong, text=True, capture_output=True)
        self.assertEqual(rejected.returncode, 1)
        self.assertIn("endpoints do not match", rejected.stderr)

    def test_both_seeds_required(self):
        for a, b in (("a", "a"), ("a", "b"), ("b", "a")):
            self.invoke(a, b, 20, code=2)
        p = subprocess.run([self.bin, "--fold-conj", "--word", ""], capture_output=True)
        self.assertEqual(p.returncode, 2)
        self.assertIn(b"--fold-conj", p.stderr)

    def test_journal_keeps_orientation_policy(self):
        opts = [self.bin, "--mode", "bidir-conj", "--threads", "1", "--class", "3",
                "--beam", "16", "--maxlen", "80", "--steps", "2", "--light-only",
                "--word", contact.J, "--word-b", contact.P]
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "save"
            first = subprocess.run([*opts, "--fold-conj", "--checkpoint", path,
                                    "--pause-after", "1"], capture_output=True)
            self.assertEqual(first.returncode, 3, first.stderr)
            wrong = subprocess.run([*opts, "--resume", path], capture_output=True)
            self.assertEqual(wrong.returncode, 2)
            self.assertIn(b"checkpoint", wrong.stderr)
            resumed = subprocess.run([*opts, "--resume", path, "--fold-conj"], capture_output=True)
            self.assertEqual(resumed.returncode, 1, resumed.stderr)

    def test_explicit_fleet_setting(self):
        def spec(mode="bidir-conj", **more):
            raw = dict(id="test_fold", mode=mode, word=contact.J, word_b=contact.P, **more)
            return fleet.build_scheduled_job_specs(dict(split_finiteness_jobs=[], j2_jobs=[raw]))[0]

        stock, folded = spec(), spec(fold_conj=True)
        self.assertNotIn("--fold-conj", stock["solver_argv_base"])
        self.assertIn("--fold-conj", folded["solver_argv_base"])
        self.assertEqual(stock["claim"], folded["claim"])
        self.assertEqual(stock["verifier_argv"], folded["verifier_argv"])
        self.assertNotEqual(stock["search_sig"], folded["search_sig"])
        with self.assertRaises(ValueError):
            spec(fold_conj=1)
        with self.assertRaises(ValueError):
            spec("collapse", fold_conj=True)
        raw = dict(id="bad", mode="bidir-conj", word=contact.J, word_b="a", fold_conj=True)
        with self.assertRaisesRegex(ValueError, "theta-fixed"):
            fleet.build_scheduled_job_specs(dict(split_finiteness_jobs=[], j2_jobs=[raw]))


if __name__ == "__main__":
    unittest.main()
