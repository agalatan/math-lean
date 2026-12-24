"""Cross-check production executables built by selftest.sh (codex-8e3d, #837)."""
import itertools
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

VERIFY = Path(__file__).resolve().parents[1] / "verifier" / "verify_cert.py"
J2 = "aabABABaBBabAbABababABBABaBabAABabbabAbbAB"


def matrices(word):
    # Independent integer arithmetic for a -> [[1,2],[0,1]], b -> [[1,0],[2,1]].
    x, y, z, t = 1, 0, 0, 1
    for letter in word:
        n = 2 if letter.islower() else -2
        if letter in "aA":
            y, t = y + n * x, t + n * z
        elif letter in "bB":
            x, z = x + n * y, z + n * t
        else:
            raise ValueError(letter)
    return x, y, z, t


class TestSolverReplay(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        # selftest supplies its freshly built executables. Standalone discovery
        # also works, without relying on any preinstalled Burnside binaries.
        supplied = os.environ.get("BURNSIDE_TEST_BIN")
        if supplied:
            dest = Path(supplied).resolve()
        else:
            tmp = tempfile.TemporaryDirectory()
            cls.addClassCleanup(tmp.cleanup)
            dest = Path(tmp.name).resolve()
            for name in ("bbeam", "c5bfs"):
                source = VERIFY.parents[1] / "engine" / (name + ".cpp")
                subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-O3", "-pthread",
                                source, "-o", dest / name], check=True)
        cls.beam, cls.c5 = dest / "bbeam", dest / "c5bfs"

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name)

    def invoke(self, *args, data=None, code=0):
        proc = subprocess.run(args, input=data, text=True, capture_output=True, cwd=self.work, timeout=60)
        self.assertEqual(proc.returncode, code, (args, proc.stdout, proc.stderr))
        return proc

    def replay(self, proof, *args, reject=False):
        result = self.invoke(sys.executable, "-O", VERIFY, *args, data=proof, code=int(reject))
        if reject:
            self.assertIn("REJECTED:", result.stderr)
        else:
            self.assertIn("ACCEPTED", result.stdout)

    def test_linear_factor_order_and_conjugation(self):
        # Both endpoints have a common nonempty middle, with distinct
        # fifth powers inserted at nonzero cuts. Recheck the exported product.
        u, v = "baaaaaB" + "ab"*5, "abbbbbA" + "baaaaaB"
        dest = self.work / "roots.json"
        args = ["--lhs", u, "--rhs", v]
        for threads in ("1", "2"):
            proof = self.invoke(self.beam, "--mode", "bidir-eq", *args, "--threads", threads, "--pair-guide",
                                "--class", "3", "--steps", "1", "--beam", "100", "--maxlen", "28").stdout
            self.assertEqual(proof.count("LinearTurn 1:"), 2)
            self.replay(proof, *args, "--max-root-len", "2", "--emit-factors", dest)
            out = json.loads(dest.read_text())
            self.assertEqual((out["lhs"], out["rhs"], out["num_fifth_powers"]), (u, v, 2))
            r, s = out["roots"]
            want = matrices(u + v[::-1].swapcase())
            self.assertEqual(matrices(r*5 + s*5), want)
            self.assertNotEqual(matrices(s*5 + r*5), want)
            self.replay(proof, *args, "--max-root-len", "1", reject=True)
            self.replay(proof, "--target", u, "--target-b", v, reject=True)

    def test_two_sided_conjugacy_with_nonempty_meeting(self):
        a, b = "ab"*5 + "baaaaa", "bbbbbb" + "aaaaa"
        proof = self.invoke(self.beam, "--mode", "bidir-conj", "--word", a, "--word-b", b,
                            "--threads", "2", "--light-only", "--class", "3", "--steps", "1",
                            "--beam", "100", "--maxlen", "28").stdout
        self.assertEqual(proof.count("Turn 1:"), 2)
        self.replay(proof, "--target", a, "--target-b", b, "--max-root-len", "5")
        self.replay(proof, "--lhs", a, "--rhs", b, reject=True)
        self.replay(proof, "--target", a, "--target-b", b + "b", reject=True)

    def test_pair_guide_multistep(self):
        # burnside-5/data/Products.txt, row 20. The matched-budget comparison
        # found this with the overlap quota. Require a replayable success,
        # without requiring another ranking to continue missing it.
        word = "aabAAbABabAAbAbABaBBabABabbababABab"
        cut = len(word) // 2
        endpoints = ["--lhs", word[:cut], "--rhs", word[cut:][::-1].swapcase()]
        proof = self.invoke(self.beam, "--mode", "bidir-eq", *endpoints, "--pair-guide",
                            "--class", "3", "--threads", "1", "--beam", "16",
                            "--steps", "6", "--maxlen", "48", "--zeta", "0").stdout
        self.assertIn("LinearTurn 2:", proof)
        dest = self.work / "roots.json"
        self.replay(proof, *endpoints, "--emit-factors", dest)
        roots = json.loads(dest.read_text())["roots"]
        self.assertEqual(matrices("".join(w*5 for w in roots)), matrices(word))

    def test_guided_reflection_with_compact_tails(self):
        # Exercise #839's reflected join with #840's compact roots and
        # tail pruning while #841 selects a very narrow guided frontier.
        u, v = "ababABB" * 10, "AABabab" * 10
        endpoints = ["--lhs", u, "--rhs", v]
        proof = self.invoke(self.beam, "--mode", "bidir-eq", *endpoints,
                            "--class", "3", "--threads", "1", "--steps", "2",
                            "--beam", "4", "--maxlen", "70", "--pair-guide",
                            "--tail-prune", "--brick-profile", "compact33").stdout
        dest = self.work / "roots.json"
        self.replay(proof, *endpoints, "--emit-factors", dest)
        roots = json.loads(dest.read_text())["roots"]
        self.assertEqual(len(roots), 4)
        self.assertEqual(matrices("".join(w*5 for w in roots)), matrices(u + v[::-1].swapcase()))

    def test_modes_reject_ignored_endpoints_before_any_success(self):
        for flag, weight in (("--alpha", "nan"), ("--beta", "inf"), ("--zeta", "-0.1"),
                             ("--alpha", "3e307")):
            with self.subTest(flag=flag, weight=weight):
                result = self.invoke(self.beam, "--word", "aaaaa", flag, weight, code=2)
                self.assertIn("invalid value for " + flag, result.stderr)
                self.assertFalse(result.stdout)
        for args in (["--word", "aaaaa", "--word-b", "b"],
                     ["--word", "", "--pair-guide"],
                     ["--mode", "bidir-eq", "--lhs", "a", "--rhs", "a", "--word", "b"],
                     ["--mode", "bidir-conj", "--word", "ab", "--word-b", "ba", "--rhs", ""],
                     ["--word", "", "--no-mirror", "--mirror-aut", "AbaB"],
                     ["--word", "aaaaa", "--alpha", "3e307", "--beta", "2e307"],
                     ["--word", "", "--mirror-aut", "BaAb"],
                     ["--word", "", "--steps", "2junk"], ["--word", "", "--beta", "0.5x"]):
            with self.subTest(args=args):
                r = self.invoke(self.beam, *args, "--telemetry", "progress", code=2)
                self.assertEqual(r.stdout, "")
                self.assertFalse((self.work / "progress").exists())

    def test_c5_mixed_power_shear_proof(self):
        word = "bba"*5 + "abaB"*5 + "aabb"*5 + "BAAB"*5
        (self.work / "jobs").write_text(f"mixed 50 3000 {word}\n")
        for threads, opts in (("1", []), ("2", ["--exact-p"])):
            self.invoke(self.c5, "--threads", threads, *opts, "--jobs", "jobs", "--emit-cert", "mixed.cert")
            proof = (self.work / "mixed.cert").read_text()
            self.assertIn("C5Turn 2: A ", proof)
            self.assertIn("C5Turn 4: P ", proof)
            self.replay(proof, "--c5-target", word)
            self.replay(proof, "--c5-target", word[::-1].swapcase())
            self.replay(proof, "--c5-target", J2, reject=True)
            self.export_product(word, "mixed.cert")
            self.export_product("a" + word[::-1].swapcase() + "A", "mixed.cert")
            for field, altered in ((" b=4 ", " b=1 "), (" bal=1 ", " bal=0 ")):
                self.assertIn(field, proof)
                self.replay(proof.replace(field, altered, 1), "--c5-target", word, reject=True)
                (self.work / "bad").write_text(proof.replace(field, altered, 1))
                self.assertFalse(self.invoke(sys.executable, "-O", VERIFY.with_name("export_product.py"),
                                             "--c5", "--target", word, "bad", code=2).stdout)

    def export_product(self, word, cert):
        line = self.invoke(sys.executable, "-O", VERIFY.with_name("export_product.py"),
                           "--c5", "--target", word, cert).stdout
        target, *roots = line.split()
        self.assertTrue(roots)
        self.assertEqual(matrices(target), matrices(word))
        self.assertEqual(matrices("".join(w*5 for w in roots)), matrices(word))

    def test_census_row_13(self):
        # burnside-wordsearch/census/open80.txt, multiple shears and cuts.
        word = "AABBaabABBABBabbabAbABBaBabABABBababAbbABBaBBab"
        (self.work / "jobs").write_text(f"row13 42 10000 {word}\n")
        self.invoke(self.c5, "--threads", "2", "--jobs", "jobs", "--emit-cert", "row.cert")
        self.assertGreaterEqual((self.work / "row.cert").read_text().count(": A "), 2)
        self.export_product(word, "row.cert")

    def test_progress_across_batch_boundaries(self):
        (self.work / "jobs").write_text(f"j2 42 10000 {J2}\n")
        totals = []
        for threads in ("1", "2"):
            log = "log" + threads
            self.invoke(self.c5, "--threads", threads, "--jobs", "jobs", "--telemetry", log)
            rows = [json.loads(s) for s in (self.work / log).read_text().splitlines()]
            end = rows[-1]
            self.assertEqual(end["status"], "EXHAUSTED-UNCONDITIONAL-GRAPH")
            self.assertGreater(end["expanded"], 1000)
            self.assertEqual(end["expanded"], end["states"])
            self.assertEqual([r["expanded"] // 256 for r in rows[:-1]],
                             list(range(1, end["expanded"] // 256 + 1)))
            totals.append(end["states"])
        self.assertEqual(*totals)

    def test_j2_rotations_and_grid(self):
        cases = []
        for w in (J2, J2[::-1].swapcase()):
            cases.extend((w[k:]+w[:k], "LIMIT") for k in range(len(w)))
        for p in itertools.permutations(range(1, 5)):
            w = "".join("B"*i+"a"+"b"*j+"abAB"+"B"*j+"A"+"b"*i for i,j in enumerate((0,)+p))
            cases.append((w, "LIMIT" if p == (3,1,4,2) else "NOT-IN-K"))
        (self.work / "jobs").write_text("".join(f"w{i} 36 1 {w}\n" for i,(w,_) in enumerate(cases)))
        self.invoke(self.c5, "--threads", "2", "--jobs", "jobs", "--telemetry", "log")
        rows = [json.loads(s) for s in (self.work / "log").read_text().splitlines()]
        self.assertEqual([r["status"] for r in rows], [status for _,status in cases])

    def test_bad_telemetry_path(self):
        (self.work / "jobs").write_text("control 10 5 aA\n")
        for cmd in ((self.beam, "--word", "aA"), (self.c5, "--jobs", "jobs")):
            self.invoke(*cmd, "--telemetry", "missing/log", code=2)

    def test_c5_terminal_records(self):
        # Cover early exits, exhaustive traversal, and limits before and
        # during expansion. These all used to vanish from the telemetry.
        cases = [
            ('q"\\', 8, 5, "aA", "SUCCESS-UNCONDITIONAL", 1, 0),
            ("outside", 36, 5, "abAB", "NOT-IN-K", 0, 0),
            ("above", 34, 5, J2, "START-ABOVE-CAP", 1, 0),
            ("before", 36, 1, J2, "LIMIT", 1, 0),
            ("during", 50, 2, J2, "LIMIT", 2, 1),
            ("complete", 36, 500, J2, "EXHAUSTED-UNCONDITIONAL-GRAPH", 13, 13),
        ]
        (self.work / "jobs").write_text("".join(f"{n} {c} {b} {w}\n" for n,c,b,w,*_ in cases))
        run = self.invoke(self.c5, "--jobs", "jobs", "--threads", "2", "--telemetry", "log")
        rows = [json.loads(s) for s in (self.work / "log").read_text().splitlines()]
        self.assertEqual(len(rows), len(cases))
        for row, (name, cap, _, _, status, states, expanded) in zip(rows, cases):
            self.assertEqual([row[k] for k in ("job", "cap", "status", "states", "expanded")],
                             [name, cap, status, states, expanded])
            self.assertIn(status, next(s for s in run.stdout.splitlines() if s.startswith(f"RESULT {name} ")))

    def test_c5_reject_invalid_settings_before_touching_proof(self):
        (self.work / "jobs").write_text("control 10 5 aA\n")
        proof = self.work / "proof"
        proof.write_text("original")
        for args in (["--threads", "oops"], ["--threads", "0"], ["--m", "5junk"],
                     ["--mode", "conditional", "--mode", "unconditional"]):
            with self.subTest(args=args):
                self.invoke(self.c5, "--jobs", "jobs", "--emit-cert", proof, *args, code=2)
                self.assertEqual(proof.read_text(), "original")

    def test_bbeam_v12_regressions_side_min_len_repeat_clip_and_pair_guide(self):
        # 1. Per-side side_min_len in bidir-conj prevents unbounded Side-B th_prio explosion
        #    when |word_b| = 45 < |word| = 76 (Adj76 vs (AAbaBAbAB)^5).
        adj76 = "ABabABabaBAbaBAbABabaBAAbaBAbaBabABabAABaabABAbaBabABabABAbaBAbaaBAbABabaBAb"
        p45 = "AAbaBAbAB" * 5
        self.invoke(self.beam, "--mode", "bidir-conj", "--light-only",
                    "--word", adj76, "--word-b", p45,
                    "--beam", "128", "--steps", "3", "--maxlen", "112",
                    "--threads", "2", "--telemetry", "adj.log", code=1)
        adj_rows = [json.loads(s) for s in (self.work / "adj.log").read_text().splitlines()]
        self.assertLess(adj_rows[-1]["visited"], 15000)

        # 2. Normal-mode repeat/period clipping prevents fn==0 collapse beams from
        #    immediately saturating at max_len.
        bridge60 = "aBAbabABBabAbaBABabAbaBBAbabABabABaBAbbaBABabAbaBABabbABaBAb"
        self.invoke(self.beam, "--mode", "collapse", "--light-only", "--mirror-aut", "AbaB",
                    "--word", bridge60, "--beam", "256", "--steps", "6", "--maxlen", "96",
                    "--threads", "1", "--telemetry", "b60.log", code=1)
        b60_rows = [json.loads(s) for s in (self.work / "b60.log").read_text().splitlines()
                    if '"RUNNING"' in s]
        self.assertTrue(all(r["cur_len"] <= 84 for r in b60_rows), [r["cur_len"] for r in b60_rows])

        # 3. Pre-heap FrontierDistance pair-guide measures and shrinks frontier-wide pair_gap.
        lhs = "abABaBAbbaBABabAbaBABabbABaBAb"
        rhs = "baBABabbABaBAbabABaBAbbaBABabA"
        self.invoke(self.beam, "--mode", "bidir-eq", "--light-only", "--pair-guide",
                    "--lhs", lhs, "--rhs", rhs, "--beam", "256", "--steps", "4",
                    "--maxlen", "72", "--threads", "1", "--telemetry", "pg.log", code=1)
        pg_rows = [json.loads(s) for s in (self.work / "pg.log").read_text().splitlines()]
        self.assertLessEqual(pg_rows[-1]["min_len"], pg_rows[0]["start_len"])


if __name__ == "__main__":
    unittest.main()
