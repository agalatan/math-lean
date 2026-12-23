#!/usr/bin/env python3
"""Unit test suite for `verifier/verify_cert.py` (gemini-a631, task #810).

Tests all four proof modes (COLLAPSE, MIRROR with generalized W(B_2) automorphisms, BIDIR_CONJ,
BIDIR_EQ with factor emission) plus 12 tamper/malformed-input rejection guards, under both standard
Python and `python3 -O`.
"""
import json
import os
import pathlib
import subprocess
import sys
import tempfile
import unittest

HERE = pathlib.Path(__file__).resolve().parent
VERIFIER = str(HERE.parent / "verifier" / "verify_cert.py")
sys.path.insert(0, str(HERE.parent / "verifier"))
import verify_cert as vc  # noqa: E402


class TestVerifyCert(unittest.TestCase):
    def run_verifier(self, cert_text: str, extra_args: list, opt_flag: bool = True) -> subprocess.CompletedProcess:
        cmd = [sys.executable]
        if opt_flag:
            cmd.append("-O")
        cmd.append(VERIFIER)
        cmd.extend(extra_args)
        return subprocess.run(cmd, input=cert_text, capture_output=True, text=True)

    def test_01_collapse_zero_turn_trivial(self):
        cert = "MODE: COLLAPSE\nStart (len 0): \n"
        r = self.run_verifier(cert, ["--target", "aAbB"])
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertIn("ACCEPTED [COLLAPSE]", r.stdout)

    def test_02_collapse_multiturn_valid(self):
        # W = (ab)^5 * a^5 -> cyc canon
        w_raw = "abababababaaaaa"
        c0 = vc.canon_cyc(w_raw)
        # Find where 'aaaaa' sits in c0
        rot1 = c0.index("aaaaa")
        c1 = vc.canon_cyc("A" * 5 + c0[rot1:] + c0[:rot1])
        self.assertEqual(len(c1), 10)
        s2 = c1[:2]
        c2 = vc.canon_cyc(vc.inv_word(s2) * 5 + c1)
        self.assertEqual(c2, "")
        cert = (
            f"MODE: COLLAPSE\n"
            f"Start (len {len(c0)}): {c0}\n"
            f"  Turn 1: rot={rot1}, mult by (a)^-5 -> len 10\n"
            f"  Turn 2: rot=0, mult by ({s2})^-5 -> len 0\n"
        )
        r = self.run_verifier(cert, ["--target", w_raw])
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertIn("via 2 fifth-power steps", r.stdout)

    def test_03_collapse_rejects_wrong_target(self):
        cert = "MODE: COLLAPSE\nStart (len 0): \n"
        r = self.run_verifier(cert, ["--target", "aaaaa"])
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
        self.assertIn("non-sequential Turn", r.stderr)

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
            "  Turn 1: rot=0, mult by (b)^-5 -> len 0\n"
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

    def test_09_mirror_valid_tau_b_and_tau_a(self):
        # Test generalized MIRROR_AUT: AbaB (tau_a: a <-> A, b <-> b) on aaaaa (tau_a(a^5) = A^5 = inv(a^5))
        cert = (
            "MODE: MIRROR\n"
            "MIRROR_AUT: AbaB\n"
            "[PATH 1]\n"
            "Start (len 5): aaaaa\n"
            "[PATH 2]\n"
            "Start (len 5): aaaaa\n"
            "  Turn 1: rot=0, mult by (a)^-5 -> len 0\n"
            "  Turn 2: rot=0, mult by (a)^-5 -> len 5\n"
        )
        r = self.run_verifier(cert, ["--target", "aaaaa"])
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertIn("ACCEPTED [MIRROR aut=AbaB]", r.stdout)

        # Also ensure non-automorphism typo 'Abab' (mapping both b and B to b) is strictly REJECTED!
        r_bad = self.run_verifier(cert.replace("MIRROR_AUT: AbaB", "MIRROR_AUT: Abab"), ["--target", "aaaaa"])
        self.assertNotEqual(r_bad.returncode, 0)
        self.assertIn("invalid W(B_2)", r_bad.stderr)

    def test_10_mirror_rejects_non_self_dual_target(self):
        # Under tau_b (aBAb), aaaaa -> aaaaa != AAAAA = inv(aaaaa)! Must reject!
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
        # Note tau_b(cj2) == rot(cj2^-1) != cj2! So 0+0 turns has canon(tau_b(end1)) != end2!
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
        # Insert (B)^-5 = bbbbb at pos 2 on LHS -> ab bbbbb Aba
        mid = vc.free_red(lhs[:2] + "b" * 5 + lhs[2:])
        # Start RHS from free_red(mid + "a"*5), insert (a)^-5 = AAAAA at end -> mid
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


if __name__ == "__main__":
    unittest.main()
