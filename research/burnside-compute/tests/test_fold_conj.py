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

    def test_projected_ranking_and_resume(self):
        args = [self.bin, "--mode", "bidir-conj", "--threads", "1", "--class", "3",
                "--beam", "128", "--maxlen", "86", "--steps", "2", "--light-only",
                "--word", contact.J, "--word-b", contact.P, "--zeta", "0"]
        guide = ["--light-meet", "1323110034"]
        with tempfile.TemporaryDirectory() as d:
            path, log = Path(d)/"save", Path(d)/"log"
            run = subprocess.run([*args, *guide, "--checkpoint", path, "--telemetry", log,
                                  "--pause-after", "1"], capture_output=True)
            self.assertEqual(run.returncode, 3, run.stderr)
            row = json.loads(log.read_text().splitlines()[0])
            self.assertEqual(row["light_meet"], guide[1])
            self.assertEqual(row["visited"], 1140)
            self.assertEqual((row["meet_front_a"], row["meet_front_b"]), (6, 5))
            for bad in ([], ["--light-meet", "1323110033"], ["--light-meet", "0"*13 + guide[1]]):
                wrong = subprocess.run([*args, *bad, "--resume", path], capture_output=True)
                self.assertEqual(wrong.returncode, 2)
                self.assertIn(b"checkpoint", wrong.stderr)
            for attempt in (1, 2):
                resumed = subprocess.run([*args, *guide, "--resume", path, "--telemetry", log],
                                         capture_output=True)
                self.assertEqual(resumed.returncode, 1, resumed.stderr)
                end = json.loads(log.read_text().splitlines()[-1])
                self.assertEqual(end["status"], "FINISHED_NO_HIT")
                self.assertEqual(end["resume_step"], attempt)
                distances = (end["meet_front_a"], end["meet_front_b"])
                if attempt == 1:
                    expected = distances
                else:
                    self.assertEqual(expected, distances)

    def test_full_penalty_against_journal(self):
        import j2_guide
        rhs, right, goal = j2_guide.CASES[0]
        with tempfile.TemporaryDirectory() as d:
            path, log = Path(d)/"save", Path(d)/"log"
            args = [self.bin, "--mode", "bidir-conj", "--threads", "1", "--class", "3",
                    "--beam", "128", "--maxlen", "86", "--steps", "2", "--light-only",
                    "--word", contact.J, "--word-b", rhs, "--zeta", "0", "--light-meet", goal,
                    "--checkpoint", path, "--telemetry", log]
            run = subprocess.run(args, capture_output=True)
            self.assertEqual(run.returncode, 1, run.stderr)
            rows = [json.loads(row) for row in log.read_text().splitlines()]
            self.assertEqual(rows[-1]["status"], "FINISHED_NO_HIT")
            self.assertTrue(all(row["light_meet"] == goal for row in rows))
            self.assertEqual(len(rows), 3)
            # The first layer fits both candidate heaps in full. At the
            # second, compare telemetry against the actual retained records.
            self.assertEqual((rows[0]["meet_front_a"], rows[0]["meet_front_b"]), (360, 494))
            result = j2_guide.read_layers(path, rows[:-1], right, goal, True, None)
            self.assertEqual(result["common_33"], 0)

    def test_guide_never_substitutes_for_word_equality(self):
        # The zero vector matches the projection of both endpoints already.
        args = [self.bin, "--mode", "bidir-conj", "--threads", "1", "--class", "3",
                "--beam", "16", "--steps", "1", "--light-only", "--fold-conj"]
        words = ["--word", "bbbbb", "--word-b", ""]
        flags = ["--light-meet", "0000000000"]
        run = subprocess.run([*args, *flags, *words], text=True, capture_output=True)
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertIn("Turn 1:", run.stdout)
        subprocess.run([sys.executable, "-BO", ROOT / "verifier/verify_cert.py", "--target",
                        "bbbbb", "--target-b", "", "--max-root-len", "5"], input=run.stdout,
                       text=True, capture_output=True, check=True)
        for opts in ([*flags, "--max-trie-p", "4"], ["--light-meet", "0000000005"],
                     ["--light-meet", ""], ["--light-meet", "000000000"]):
            bad = subprocess.run([*args, *opts, *words], capture_output=True)
            self.assertEqual(bad.returncode, 2, bad.stderr)
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "save"
            for left, right in (("b", "b"), ("bbbbb", "b")):
                noncentral = subprocess.run([*args, *flags, "--word", left, "--word-b", right,
                                             "--checkpoint", path], capture_output=True)
                self.assertEqual(noncentral.returncode, 2)
                self.assertIn(b"trivial in R", noncentral.stderr)
                self.assertFalse(path.exists())
            retry = subprocess.run([*args, *flags, *words, "--checkpoint", path], capture_output=True)
            self.assertEqual(retry.returncode, 0, retry.stderr)

    def test_meeting_signature(self):
        def spec(**more):
            raw = dict(id="test_meet", mode="bidir-conj", word=contact.J, word_b=contact.P,
                       light_only=True)
            raw.update(more)
            return fleet.build_scheduled_job_specs(dict(split_finiteness_jobs=[], j2_jobs=[raw]))[0]

        digits = "1323110034"
        stock, guided = spec(), spec(light_meet=digits)
        self.assertNotIn("--light-meet", stock["solver_argv_base"])
        self.assertIn("--light-meet", guided["solver_argv_base"])
        self.assertEqual(stock["verifier_argv"], guided["verifier_argv"])
        self.assertEqual(stock["claim"], guided["claim"])
        self.assertEqual(guided["search_sig"]["light_meet"], digits)
        long = "1022141130100" + digits
        self.assertIn(long, spec(light_meet=long)["solver_argv_base"])
        self.assertEqual(spec(light_meet=long)["search_sig"]["light_meet"], long)
        for bad in (None, 1323110034, True, "0123456789", "01234", "0"*11, "0"*22, "0"*24):
            with self.assertRaisesRegex(ValueError, "light_meet"):
                spec(light_meet=bad)
        for extra in (dict(mode="collapse"), dict(light_only=False), dict(max_trie_p=4),
                      dict(word_b="ab")):
            with self.assertRaisesRegex(ValueError, "light_meet"):
                spec(light_meet=digits, **extra)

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
