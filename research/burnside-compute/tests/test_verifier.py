#!/usr/bin/env python3
"""Unit & regression test suite for verifier/verify_cert.py (gemini-a631, task #810).

Runs under both normal Python and `python3 -O` (ensuring zero reliance on `assert`).
Includes negative regression transcripts for every review finding:
  - False MIRROR automorphism `BaAb` on `baabABAB` (codex-2f29) and `aabABABb` (codex-8e3d),
    plus independent verification of all 7 W(B_2) signed generator automorphisms (`BabA` for rot270).
  - Strict CLI statement-to-mode binding (`--target aaaaa --target-b b` rejecting `MODE: COLLAPSE`,
    mixed turn types, stray `MIRROR_AUT`, incompatible `--emit-factors`).
  - Independent `--max-root-len` enforcement for G_5 light-only conjugacy claims.
  - `MODE: C5BFS` (`--c5-target`) unconditional (P+A) replay verification.
"""
import json
import os
import pathlib
import subprocess
import sys
import tempfile
import unittest

HERE = pathlib.Path(__file__).resolve().parent
VERIFIER = HERE.parent / "verifier" / "verify_cert.py"
sys.path.insert(0, str(HERE.parent / "verifier"))
import verify_cert as vc  # noqa: E402


class TestVerifyCert(unittest.TestCase):
    def run_verifier(self, cert_text: str, extra_args: list, opt_flag: bool = True) -> subprocess.CompletedProcess:
        cmd = [sys.executable]
        if opt_flag:
            cmd.append("-O")
        cmd.append(str(VERIFIER))
        cmd.extend(extra_args)
        return subprocess.run(cmd, input=cert_text, text=True, capture_output=True)

    def test_01_collapse_zero_turn_trivial(self):
        r = self.run_verifier("MODE: COLLAPSE\nStart (len 0): \n", ["--target", "aA"])
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertIn("ACCEPTED [COLLAPSE]", r.stdout)

    def test_02_collapse_multiturn_valid(self):
        w0 = vc.canon_cyc("aaaaabbbbb")
        idx_b = w0.index("bbbb") if "bbbbb" in w0 else 0
        w1 = vc.canon_cyc("B" * 5 + (w0[idx_b:] + w0[:idx_b]))
        w2 = vc.canon_cyc("A" * 5 + w1)
        self.assertEqual(w2, "")
        cert = (
            f"MODE: COLLAPSE\n"
            f"Start (len {len(w0)}): {w0}\n"
            f"  Turn 1: rot={idx_b}, mult by (b)^-5 -> len {len(w1)} (Fox=5)\n"
            f"  Turn 2: rot=0, mult by (a)^-5 -> len 0 (Fox=0)\n"
        )
        r = self.run_verifier(cert, ["--target", "aaaaabbbbb"])
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertIn("via 2 fifth-power steps", r.stdout)

    def test_03_collapse_rejects_wrong_target(self):
        cert = "MODE: COLLAPSE\nStart (len 5): aaaaa\n  Turn 1: rot=0, mult by (a)^-5 -> len 0\n"
        r = self.run_verifier(cert, ["--target", "bbbbb"])
        self.assertNotEqual(r.returncode, 0)
        self.assertIn("REJECTED", r.stderr)

    def test_04_collapse_rejects_multiple_starts(self):
        cert = (
            "MODE: COLLAPSE\n"
            "Start (len 5): aaaaa\n"
            "Start (len 0): \n"
        )
        r = self.run_verifier(cert, ["--target", "aaaaa"])
        self.assertNotEqual(r.returncode, 0)
        self.assertIn("multiple Start", r.stderr)

    def test_05_collapse_rejects_nonsequential_turn(self):
        cert = (
            "MODE: COLLAPSE\n"
            "Start (len 5): aaaaa\n"
            "  Turn 2: rot=0, mult by (a)^-5 -> len 0\n"
        )
        r = self.run_verifier(cert, ["--target", "aaaaa"])
        self.assertNotEqual(r.returncode, 0)
        self.assertIn("non-sequential", r.stderr)

    def test_06_collapse_rejects_out_of_bounds_rot(self):
        cert = (
            "MODE: COLLAPSE\n"
            "Start (len 5): aaaaa\n"
            "  Turn 1: rot=5, mult by (a)^-5 -> len 0\n"
        )
        r = self.run_verifier(cert, ["--target", "aaaaa"])
        self.assertNotEqual(r.returncode, 0)
        self.assertIn("out of bounds", r.stderr)

    def test_07_collapse_rejects_length_lie_under_python_O(self):
        cert = (
            "MODE: COLLAPSE\n"
            "Start (len 5): aaaaa\n"
            "  Turn 1: rot=0, mult by (a)^-5 -> len 3\n"
        )
        r = self.run_verifier(cert, ["--target", "aaaaa"], opt_flag=True)
        self.assertNotEqual(r.returncode, 0)
        self.assertIn("replay length", r.stderr)

    def test_08_collapse_rejects_malformed_turn_line(self):
        cert = (
            "MODE: COLLAPSE\n"
            "Start (len 5): aaaaa\n"
            "  Turn 1: rot=0, mult by (a)^-5 -> len 0 EXTRA_GARBAGE\n"
        )
        r = self.run_verifier(cert, ["--target", "aaaaa"])
        self.assertNotEqual(r.returncode, 0)
        self.assertIn("malformed", r.stderr)

    def test_09_mirror_valid_tau_b_tau_a_and_rot270_BabA(self):
        # 1) AbaB (tau_a: a <-> A, b <-> b) on aaaaa
        cert_a = (
            "MODE: MIRROR\n"
            "MIRROR_AUT: AbaB\n"
            "[PATH 1]\n"
            "Start (len 5): aaaaa\n"
            "[PATH 2]\n"
            "Start (len 5): aaaaa\n"
            "  Turn 1: rot=0, mult by (a)^-5 -> len 0\n"
            "  Turn 2: rot=0, mult by (a)^-5 -> len 5\n"
        )
        r = self.run_verifier(cert_a, ["--target", "aaaaa"])
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertIn("ACCEPTED [MIRROR aut=AbaB]", r.stdout)

        # 2) All 7 entries of VALID_WB2_AUTS must satisfy is_valid_wb2_aut and map aA -> "" and bB -> ""
        self.assertEqual(vc.VALID_WB2_AUTS, {"aBAb", "AbaB", "ABab", "baBA", "BAba", "bABa", "BabA"})
        for m4 in vc.VALID_WB2_AUTS:
            self.assertTrue(vc.is_valid_wb2_aut(m4), m4)
            self.assertEqual(vc.free_red(vc.apply_wb2_aut(m4, "aA")), "")
            self.assertEqual(vc.free_red(vc.apply_wb2_aut(m4, "bB")), "")

        # 3) Valid BAba (swap_inv: a<->B, b<->A) on ababababab: BAba(ab) = BA = (ab)^-1!
        #    Whereas order-4 rotation BabA (rot270: a->B, b->a) satisfies BabA^2 = tau_ab, so
        #    BabA(w) ~_cyc w^-1 has NO non-empty solution in F_2 and must be rejected on ababababab!
        w_ab5 = vc.canon_cyc("ababababab")
        cert_swap_inv = (
            "MODE: MIRROR\n"
            "MIRROR_AUT: BAba\n"
            "[PATH 1]\n"
            f"Start (len 10): {w_ab5}\n"
            "  Turn 1: rot=0, mult by (ab)^-5 -> len 0\n"
            "[PATH 2]\n"
            f"Start (len 10): {w_ab5}\n"
            "  Turn 1: rot=0, mult by (ab)^-5 -> len 0\n"
        )
        r_si = self.run_verifier(cert_swap_inv, ["--target", "ababababab"])
        self.assertEqual(r_si.returncode, 0, r_si.stderr)
        self.assertIn("ACCEPTED [MIRROR aut=BAba]", r_si.stdout)

        r270 = self.run_verifier(cert_swap_inv.replace("MIRROR_AUT: BAba", "MIRROR_AUT: BabA"), ["--target", "ababababab"])
        self.assertNotEqual(r270.returncode, 0)
        self.assertIn("mirror test invalid", r270.stderr)

    def test_10_mirror_rejects_non_self_dual_target(self):
        cert = (
            "MODE: MIRROR\n"
            "MIRROR_AUT: aBAb\n"
            "[PATH 1]\n"
            "Start (len 5): aaaaa\n"
            "[PATH 2]\n"
            "Start (len 5): aaaaa\n"
        )
        r = self.run_verifier(cert, ["--target", "aaaaa"])
        self.assertNotEqual(r.returncode, 0)
        self.assertIn("mirror test invalid", r.stderr)

    def test_11_mirror_rejects_endpoint_mismatch(self):
        j2 = "aabABABaBBabAbABababABBABaBabAABabbabAbbAB"
        cj2 = vc.canon_cyc(j2)
        cert = (
            f"MODE: MIRROR\n"
            f"[PATH 1]\nStart (len 42): {cj2}\n"
            f"[PATH 2]\nStart (len 42): {cj2}\n"
        )
        r = self.run_verifier(cert, ["--target", j2])
        self.assertNotEqual(r.returncode, 0)
        self.assertIn("mirror endpoint mismatch", r.stderr)

    def test_12_bidir_conj_valid_and_invalid(self):
        j2 = "aabABABaBBabAbABababABBABaBabAABabbabAbbAB"
        cj2 = vc.canon_cyc(j2)
        end1 = vc.canon_cyc("A" * 5 + cj2)
        cert = (
            f"MODE: BIDIR_CONJ\n"
            f"[PATH A]\nStart (len 42): {cj2}\n  Turn 1: rot=0, mult by (a)^-5 -> len {len(end1)}\n"
            f"[PATH B]\nStart (len {len(end1)}): {end1}\n"
        )
        r = self.run_verifier(cert, ["--target", j2, "--target-b", end1])
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertIn("ACCEPTED [BIDIR_CONJ]", r.stdout)

        r_bad = self.run_verifier(cert, ["--target", j2, "--target-b", j2])
        self.assertNotEqual(r_bad.returncode, 0)

    def test_13_bidir_eq_reconstructs_exact_free_group_factors(self):
        lhs = "abAba"
        mid = vc.free_red(lhs[:2] + "b" * 5 + lhs[2:])
        rhs = vc.free_red(mid + "a" * 5)
        cert = (
            f"MODE: BIDIR_EQ\n"
            f"[PATH LHS]\nStart (len {len(lhs)}): {lhs}\n"
            f"  LinearTurn 1: pos=2, insert (B)^-5 -> len {len(mid)}\n"
            f"[PATH RHS]\nStart (len {len(rhs)}): {rhs}\n"
            f"  LinearTurn 1: pos={len(rhs)}, insert (a)^-5 -> len {len(mid)}\n"
        )
        with tempfile.NamedTemporaryFile(suffix=".json", delete=False) as tf:
            fpath = tf.name
        try:
            r = self.run_verifier(cert, ["--lhs", lhs, "--rhs", rhs, "--emit-factors", fpath])
            self.assertEqual(r.returncode, 0, r.stderr)
            data = json.loads(pathlib.Path(fpath).read_text(encoding="utf-8"))
            self.assertEqual(data["num_fifth_powers"], 2)
            prod = ""
            for rt in data["roots"]:
                prod = vc.free_red(prod + rt * 5)
            self.assertEqual(prod, vc.free_red(lhs + vc.inv_word(rhs)))
        finally:
            if os.path.exists(fpath):
                os.remove(fpath)

    def test_14_regression_false_mirror_BaAb_transcripts_rejected(self):
        # Exact negative regression transcript 1 from codex-2f29 ([a,b] != 1 in UT_3(F_5)):
        cert_2f29 = (
            "MODE: MIRROR\n"
            "MIRROR_AUT: BaAb\n"
            "[PATH 1]\n"
            "Start (len 4): abAB\n"
            "Turn 1: rot=2, mult by (A)^-5 -> len 7\n"
            "Turn 2: rot=4, mult by (B)^-5 -> len 10\n"
            "[PATH 2]\n"
            "Start (len 4): abAB\n"
            "Turn 1: rot=1, mult by (b)^-5 -> len 7\n"
            "Turn 2: rot=5, mult by (A)^-5 -> len 10\n"
        )
        r1 = self.run_verifier(cert_2f29, ["--target", "baabABAB"])
        self.assertNotEqual(r1.returncode, 0)
        self.assertIn("REJECTED", r1.stderr)

        # Exact negative regression transcript 2 from codex-8e3d:
        cert_8e3d = (
            "MODE: MIRROR\n"
            "MIRROR_AUT: BaAb\n"
            "[PATH 1]\n"
            "Start (len 4): abAB\n"
            "Turn 1: rot=2, mult by (abaBA)^-5 -> len 13\n"
            "[PATH 2]\n"
            "Start (len 4): abAB\n"
            "Turn 1: rot=0, mult by (a)^-5 -> len 7\n"
        )
        r2 = self.run_verifier(cert_8e3d, ["--target", "aabABABb"])
        self.assertNotEqual(r2.returncode, 0)
        self.assertIn("REJECTED", r2.stderr)

        # Also ensure Abab typo and identity abAB are rejected
        for bad_aut in ("BaAb", "Abab", "abAB"):
            self.assertFalse(vc.is_valid_wb2_aut(bad_aut))

    def test_15_regression_cli_statement_binding_rejects_mode_and_turn_mismatch(self):
        # Exact reproduction from codex-2f29 & codex-8e3d: --target aaaaa --target-b b with MODE: COLLAPSE must FAIL!
        collapse_cert = (
            "MODE: COLLAPSE\n"
            "Start (len 5): aaaaa\n"
            "  Turn 1: rot=0, mult by (a)^-5 -> len 0\n"
        )
        r_conj_spoof = self.run_verifier(collapse_cert, ["--target", "aaaaa", "--target-b", "b"])
        self.assertNotEqual(r_conj_spoof.returncode, 0)
        self.assertIn("incompatible", r_conj_spoof.stderr)

        # --lhs/--rhs with MODE: COLLAPSE must FAIL
        r_eq_spoof = self.run_verifier(collapse_cert, ["--lhs", "aaaaa", "--rhs", ""])
        self.assertNotEqual(r_eq_spoof.returncode, 0)

        # Mixed --target and --lhs/--rhs must FAIL
        r_mixed_cli = self.run_verifier(collapse_cert, ["--target", "aaaaa", "--lhs", "aaaaa", "--rhs", ""])
        self.assertNotEqual(r_mixed_cli.returncode, 0)

        # MIRROR_AUT inside COLLAPSE must FAIL
        r_stray_aut = self.run_verifier("MODE: COLLAPSE\nMIRROR_AUT: aBAb\nStart (len 0): \n", ["--target", "aA"])
        self.assertNotEqual(r_stray_aut.returncode, 0)

        # Cyclic Turn inside BIDIR_EQ must FAIL
        bad_eq = (
            "MODE: BIDIR_EQ\n"
            "[PATH LHS]\nStart (len 5): aaaaa\n  Turn 1: rot=0, mult by (a)^-5 -> len 0\n"
            "[PATH RHS]\nStart (len 0): \n"
        )
        r_bad_turn = self.run_verifier(bad_eq, ["--lhs", "aaaaa", "--rhs", ""])
        self.assertNotEqual(r_bad_turn.returncode, 0)

    def test_16_max_root_len_enforced_for_g5_light_claims(self):
        # 5-letter cyclic root 'aabAB' passes --max-root-len 5, whereas 6-letter cyclic root 'aaaaab' is REJECTED!
        w5 = vc.canon_cyc("aabAB" * 5)
        cert5 = (
            f"MODE: BIDIR_CONJ\n"
            f"[PATH A]\nStart (len {len(w5)}): {w5}\n  Turn 1: rot=0, mult by ({w5[:5]})^-5 -> len 0\n"
            f"[PATH B]\nStart (len 0): \n"
        )
        r_ok = self.run_verifier(cert5, ["--target", w5, "--target-b", "", "--max-root-len", "5"])
        self.assertEqual(r_ok.returncode, 0, r_ok.stderr)
        self.assertIn("max_root_len=5", r_ok.stdout)

        w6 = vc.canon_cyc("aaaaab" * 5)
        cert6 = (
            f"MODE: BIDIR_CONJ\n"
            f"[PATH A]\nStart (len 30): {w6}\n  Turn 1: rot=0, mult by (aaaaab)^-5 -> len 0\n"
            f"[PATH B]\nStart (len 0): \n"
        )
        r_fail = self.run_verifier(cert6, ["--target", w6, "--target-b", "", "--max-root-len", "5"])
        self.assertNotEqual(r_fail.returncode, 0)
        self.assertIn("exceeds --max-root-len 5", r_fail.stderr)

    def test_17_c5bfs_uncond_certificate_replay(self):
        # (ab)^5 = 1111111111 collapses in 1 P-step: mult=(BA)^5 -> len 0 canon=
        cert_c5 = (
            "MODE: C5BFS\n"
            "C5Start (len 10): 1111111111\n"
            "  C5Turn 1: P rot=0 mult=(BA)^5 -> len 0 canon=\n"
        )
        r_ok = self.run_verifier(cert_c5, ["--c5-target", "xyxyxyxyxy"])
        self.assertEqual(r_ok.returncode, 0, r_ok.stderr)
        self.assertIn("ACCEPTED [C5BFS_UNCOND]", r_ok.stdout)

        # Reject if --target is used instead of --c5-target, or if wrong target word is passed
        r_wrong_flag = self.run_verifier(cert_c5, ["--target", "ababababab"])
        self.assertNotEqual(r_wrong_flag.returncode, 0)
        r_wrong_word = self.run_verifier(cert_c5, ["--c5-target", "aabABABaBBabAbABababABBABaBabAABabbabAbbAB"])
        self.assertNotEqual(r_wrong_word.returncode, 0)

    def test_18_regression_rejects_stray_c5_records_in_non_c5_modes(self):
        # 1) codex-8e3d reproduction: C5Start AFTER Start in MODE: COLLAPSE (must reject cleanly without KeyError!)
        after_cert = (
            "MODE: COLLAPSE\n"
            "Start (len 0): \n"
            "C5Start (len 10): 1111111111\n"
        )
        r_after = self.run_verifier(after_cert, ["--target", "aA"])
        self.assertNotEqual(r_after.returncode, 0)
        self.assertIn("REJECTED:", r_after.stderr)
        self.assertNotIn("Traceback", r_after.stderr)

        # 2) codex-2f29 reproduction: C5Start + out-of-range C5Turn 999 BEFORE Start in MODE: COLLAPSE
        before_cert = (
            "MODE: COLLAPSE\n"
            "C5Start (len 10): 1111111111\n"
            "  C5Turn 999: P rot=999 mult=(BA)^5 -> len 0 canon=\n"
            "Start (len 0): \n"
        )
        r_before = self.run_verifier(before_cert, ["--target", "aA"])
        self.assertNotEqual(r_before.returncode, 0)
        self.assertIn("REJECTED:", r_before.stderr)
        self.assertNotIn("Traceback", r_before.stderr)

        # 3) Stray C5Start inside MIRROR, BIDIR_CONJ, and BIDIR_EQ sections
        mirror_stray = (
            "MODE: MIRROR\n"
            "MIRROR_AUT: AbaB\n"
            "[PATH 1]\nStart (len 0): \nC5Start (len 0): \n"
            "[PATH 2]\nStart (len 0): \n"
        )
        self.assertNotEqual(self.run_verifier(mirror_stray, ["--target", "aA"]).returncode, 0)

        conj_stray = (
            "MODE: BIDIR_CONJ\n"
            "[PATH A]\nStart (len 0): \nC5Start (len 0): \n"
            "[PATH B]\nStart (len 0): \n"
        )
        self.assertNotEqual(self.run_verifier(conj_stray, ["--target", "aA", "--target-b", "bB"]).returncode, 0)

        eq_stray = (
            "MODE: BIDIR_EQ\n"
            "[PATH LHS]\nStart (len 0): \nC5Start (len 0): \n"
            "[PATH RHS]\nStart (len 0): \n"
        )
        self.assertNotEqual(self.run_verifier(eq_stray, ["--lhs", "", "--rhs", ""]).returncode, 0)

    def test_19_regression_emit_factors_rejects_input_alias_and_nonregular_dest(self):
        # Exact codex-8e3d PR#57 #2 reproduction: --emit-factors ./same.cert same.cert MUST reject
        # without clobbering same.cert, and subsequent replay of same.cert MUST still pass!
        import os
        import subprocess
        import sys
        import tempfile
        from pathlib import Path

        ver_py = Path(__file__).resolve().parent.parent / "verifier" / "verify_cert.py"
        cert_bytes = b"MODE: BIDIR_EQ\n[PATH LHS]\nStart (len 1): a\n[PATH RHS]\nStart (len 1): a\n"
        with tempfile.TemporaryDirectory() as td:
            td_p = Path(td)
            same_p = td_p / "same.cert"
            same_p.write_bytes(cert_bytes)

            r_alias = subprocess.run(
                [sys.executable, "-O", str(ver_py), "--lhs", "a", "--rhs", "a",
                 "--emit-factors", str(td_p / "." / "same.cert"), str(same_p)],
                capture_output=True, text=True,
            )
            self.assertNotEqual(r_alias.returncode, 0)
            self.assertEqual(same_p.read_bytes(), cert_bytes)

            sym_p = td_p / "sym_factors.json"
            os.symlink(same_p, sym_p)
            r_sym = subprocess.run(
                [sys.executable, "-O", str(ver_py), "--lhs", "a", "--rhs", "a",
                 "--emit-factors", str(sym_p), str(same_p)],
                capture_output=True, text=True,
            )
            self.assertNotEqual(r_sym.returncode, 0)
            self.assertEqual(same_p.read_bytes(), cert_bytes)

            dir_p = td_p / "dir_dest"
            dir_p.mkdir()
            r_dir = subprocess.run(
                [sys.executable, "-O", str(ver_py), "--lhs", "a", "--rhs", "a",
                 "--emit-factors", str(dir_p), str(same_p)],
                capture_output=True, text=True,
            )
            self.assertNotEqual(r_dir.returncode, 0)

            out_json = td_p / "factors.json"
            r_ok = subprocess.run(
                [sys.executable, "-O", str(ver_py), "--lhs", "a", "--rhs", "a",
                 "--emit-factors", str(out_json), str(same_p)],
                capture_output=True, text=True, check=True,
            )
            self.assertIn("ACCEPTED [BIDIR_EQ]", r_ok.stdout)
            self.assertTrue(out_json.is_file())
            self.assertEqual(same_p.read_bytes(), cert_bytes)

    def test_20_regression_duplicate_cli_flags_xyXY_alignment_and_free_red_nonalpha(self):
        # 1) codex-2f29 #72 CLI strictness: duplicate flags MUST reject (never last-wins relax!)
        w6 = vc.canon_cyc("aaaaab" * 5)
        cert6 = (
            f"MODE: COLLAPSE\n"
            f"Start (len 30): {w6}\n"
            f"  Turn 1: rot=0, mult by (aaaaab)^-5 -> len 0\n"
        )
        r_dup_bound = self.run_verifier(cert6, ["--target", w6, "--max-root-len", "5", "--max-root-len", "0"])
        self.assertNotEqual(r_dup_bound.returncode, 0)
        self.assertIn("duplicate CLI option", r_dup_bound.stderr)

        r_dup_target = self.run_verifier("MODE: COLLAPSE\nStart (len 0): \n", ["--target", "aA", "--target", "aA"])
        self.assertNotEqual(r_dup_target.returncode, 0)
        self.assertIn("duplicate CLI option", r_dup_target.stderr)

        r_dup_lhs = self.run_verifier(
            "MODE: BIDIR_EQ\n[PATH LHS]\nStart (len 0): \n[PATH RHS]\nStart (len 0): \n",
            ["--lhs", "", "--lhs", "", "--rhs", ""],
        )
        self.assertNotEqual(r_dup_lhs.returncode, 0)

        # 2) codex-2f29 #72 §4: xyXY endpoint aliases accepted when single-alphabet, rejected when mixed with abAB
        cert_a5 = "MODE: COLLAPSE\nStart (len 5): aaaaa\n  Turn 1: rot=0, mult by (a)^-5 -> len 0\n"
        r_xy = self.run_verifier(cert_a5, ["--target", "xxxxx"])
        self.assertEqual(r_xy.returncode, 0, r_xy.stderr)

        cert_eq_a5 = (
            "MODE: BIDIR_EQ\n"
            "[PATH LHS]\nStart (len 5): aaaaa\n  LinearTurn 1: pos=0, insert (a)^-5 -> len 0\n"
            "[PATH RHS]\nStart (len 0): \n"
        )
        r_xy_eq = self.run_verifier(cert_eq_a5, ["--lhs", "xxxxx", "--rhs", ""])
        self.assertEqual(r_xy_eq.returncode, 0, r_xy_eq.stderr)

        r_mixed_eq = self.run_verifier(cert_eq_a5, ["--lhs", "xxxxx", "--rhs", "aA"])
        self.assertNotEqual(r_mixed_eq.returncode, 0)

        # 3) codex-8e3d #75 §3.1: non-cased punctuation NEVER self-cancels in free_red!
        self.assertEqual(vc.free_red("a!!"), "a!!")
        r_bang = self.run_verifier(
            "MODE: BIDIR_EQ\n[PATH LHS]\nStart (len 1): a\n[PATH RHS]\nStart (len 1): a\n",
            ["--lhs", "a!!", "--rhs", "a"],
        )
        self.assertNotEqual(r_bang.returncode, 0)


if __name__ == "__main__":
    unittest.main()
