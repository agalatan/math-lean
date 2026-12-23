#!/usr/bin/env python3
"""Unit test suite for finiteness engines, research gems, and solver calibration (gemini-a631, task #810).

Covers:
  1. `Central33Collector` (5^67 central cover duality, conjugation invariance, Q_6/Q_{4-syl} characters,
     and Central33 == 0 verification on PR #807's 46=46 Adjacent76 target & [[E_+,b],E_+]).
  2. `BF37AffineG4` (GL_6(Z[zeta_5]) affine representation + Projected Double-Area Homomorphism A_U
     vanishing on all |u| <= 4 fifth powers while separating J_2 and W_54 in G_4).
  3. `SyllableCascade` (Minimum.py half-period & k = 5m/2 - 1 neutral-step cascade) and W(B_2) mirrors.
  4. `forced_todd_coxeter_closes` (Heisenberg 25-coset exactness, <p,p^a> finiteness closure, non-closure guard).
  5. `sos_pincer` (exact Fraction(16, 3) completing-the-square identity in Q[F_2] with 0 L1 error).
  6. `hww_dag` (32 singleton defs, 33 PC actor memberships, exact F_2 macro-law instantiation).
  7. End-to-end calibration: `bbeam` solving J_1 at narrow width `--beam 512` + `c5bfs` clean promotion.
"""
import pathlib
import shutil
import subprocess
import sys
import tempfile
import unittest

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "finiteness"))
sys.path.insert(0, str(ROOT / "verifier"))

import gems  # noqa: E402
import hww_dag  # noqa: E402
import sos_pincer  # noqa: E402
import target_net  # noqa: E402
import verify_cert as vc  # noqa: E402


class TestFinitenessAndGems(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.hww = target_net.HWWCollector()
        cls.c33 = gems.Central33Collector(cls.hww.rel)

    def test_01_central33_basis_duality_and_conjugation_invariance(self):
        for idx, rt in enumerate(gems.BASIS_ROOTS_33):
            base, z = self.c33.collect(rt * 5)
            self.assertTrue(all(x == 0 for x in base), f"Basis root {rt}^5 not in N")
            expected = tuple(1 if q == idx else 0 for q in range(33))
            self.assertEqual(z, expected, f"Duality failed at slot {idx} ({rt})")

        p_j2 = self.c33.profile(target_net.J2_WORD)
        p_conj = self.c33.profile(gems.free_red("abBBA" + target_net.J2_WORD + gems.inv_w("abBBA")))
        self.assertTrue(p_j2["in_R"])
        self.assertEqual(p_j2["z"], p_conj["z"])
        self.assertEqual(p_j2["scalar_Q6"], 0)

    def test_02_central33_profiles_on_comm_eplus_adjacent76_and_s1(self):
        # [[E_+, b], E_+] lies in [N, N] <= [N, F_2] => identically ZERO across all 33 central fifth-power coords!
        eb = target_net.comm_w(target_net.E_PLUS, "b")
        comm_eplus = target_net.comm_w(eb, target_net.E_PLUS)
        prof_ce = self.c33.profile(comm_eplus)
        self.assertTrue(prof_ce["in_R"])
        self.assertEqual(prof_ce["light_lee"], 0)
        self.assertEqual(prof_ce["heavy_lee"], 0)

        # PR #807 gem: U_46 = U_34 * w_12 => [U_46, w_12] = 1 <=> U_34*w_12 = w_12*U_34 (nonzero Central33 gradient!)
        u34 = target_net.ADJ76_U46[: -len(target_net.ADJ76_W12)]
        rel76 = gems.free_red(u34 + target_net.ADJ76_W12 + gems.inv_w(target_net.ADJ76_W12 + u34))
        prof76 = self.c33.profile(rel76)
        self.assertTrue(prof76["in_R"])
        self.assertEqual(prof76["scalar_Q6"], 0)
        self.assertGreater(prof76["light_lee"] + prof76["heavy_lee"], 0)

        # Shlepkin S_1 60-letter relator has nonzero Central33 heavy Lee norm (11 across length-6 fifth powers),
        # while Positive34 (U_34 * V_29^-1) has nonzero Q_6 scalar (4) and Q_{4-syl} pair ([3, 3])!
        s1_rel = gems.free_red(target_net.S1_LHS + gems.inv_w(target_net.S1_RHS))
        prof_s1 = self.c33.profile(s1_rel)
        self.assertTrue(prof_s1["in_R"])
        self.assertEqual(prof_s1["heavy_lee"], 11)
        self.assertEqual(prof_s1["scalar_Q6"], 0)

        pos_rel = gems.free_red(target_net.U_POS34 + gems.inv_w(target_net.V_POS29))
        prof_pos = self.c33.profile(pos_rel)
        self.assertTrue(prof_pos["in_R"])
        self.assertEqual(prof_pos["scalar_Q6"], 4)
        self.assertEqual(prof_pos["q4syl_pair"], [3, 3])

    def test_03_bf37_affine_g4_and_double_area_homomorphism(self):
        # Generate all reduced nonempty words of length <= 4 and verify Phi_6(u^5) == I_6 and A_U(h u^5 h^-1) == 0!
        words_le4 = []

        def gen(cur: str, max_l: int):
            if cur:
                words_le4.append(cur)
            if len(cur) == max_l:
                return
            for ch in "abAB":
                if cur and cur[-1] == ch.swapcase():
                    continue
                gen(cur + ch, max_l)

        gen("", 4)
        self.assertGreaterEqual(len(words_le4), 160)
        for u in words_le4:
            u5 = u * 5
            self.assertTrue(gems.BF37AffineG4.is_identity(u5), f"Phi_6({u}^5) != I_6")
            conj_u5 = gems.free_red("abA" + u5 + "aBA")
            self.assertEqual(gems.BF37AffineG4.projected_double_area(conj_u5, frame=(2, 3, 1)), 0)

        # Meanwhile J_2 and W_54 are NON-IDENTITY in Phi_6 (proving infinite order in G_4 in microseconds!)
        self.assertFalse(gems.BF37AffineG4.is_identity(target_net.J2_WORD))
        self.assertFalse(gems.BF37AffineG4.is_identity(target_net.W54_WORD))

    def test_04_wb2_mirror_aut_detection_on_j1_j2_and_w54(self):
        self.assertEqual(gems.detect_mirror_aut(target_net.J1_WORD)[0], "aBAb")
        self.assertEqual(gems.detect_mirror_aut(target_net.J2_WORD)[0], "aBAb")
        # W_54 is simultaneously mirror-self-dual under BOTH tau_b ("aBAb") and tau_a ("AbaB")!
        w54_auts = [m for m, _ in gems.detect_all_mirror_auts(target_net.W54_WORD)]
        self.assertEqual(w54_auts, ["aBAb", "AbaB"])

    def test_05_neutral_step_syllable_cascade(self):
        # Build a word from two period-2 fifth powers meeting at a 4-syllable neutral run (k = 5*2/2 - 1 = 4):
        # (a b)^5 * b^-1 (a^-1 b^2)^5 b in C_5 * C_5 has 16 syllables and reduces to empty via neutral cascade!
        w_16 = target_net.to_syl("abababababBAbbaBbaBbaBbaBbab".replace("aBba", "Abb"))
        # Exact 16-syllable two-fifth-power word from Minimum.md: (ab)^5 B (Abb)^5 b
        w_exact = target_net.to_syl("ababababab" + "B" + ("Abb" * 5) + "b")
        self.assertEqual(len(w_exact), 16)
        red = gems.SyllableCascade.reduce_via_neutral_cascade(w_exact)
        self.assertEqual(red, [])

    def test_06_todd_coxeter_soundness_and_target_net_manifest(self):
        # 1) Heisenberg <u, v | u^5, v^5, (u^i v^j)^5, [u,v,u]=1, [u,v,v]=1> over <u> must close at 25 cosets (|H_3(F_5)|=125)
        # [u, v] = U V u v = [2, 3, 0, 1]; inv([u,v]) = V U v u = [3, 2, 1, 0]
        comm_uv = [2, 3, 0, 1]
        inv_comm = [3, 2, 1, 0]
        rel_uvu = inv_comm + [2] + comm_uv + [0]
        rel_uvv = inv_comm + [3] + comm_uv + [1]
        ok, n_cos = target_net.forced_todd_coxeter_closes([rel_uvu, rel_uvv], max_cosets=1000)
        self.assertTrue(ok)
        self.assertEqual(n_cos, 25)

        # 2) Pure 2-syllable fifth powers alone must NOT close at cap 400
        ok_free, _ = target_net.forced_todd_coxeter_closes([], max_cosets=400)
        self.assertFalse(ok_free)

        # 3) Every split finiteness job in build_manifest must be verified trivial in R(2,5) and Heisenberg TC certified
        mf = target_net.build_manifest(self.hww, tc_scan=True)
        self.assertGreaterEqual(len(mf["split_finiteness_jobs"]), 8)
        self.assertGreaterEqual(len(mf["s1_todd_coxeter_certified_targets"]), 1)
        self.assertEqual(mf["s1_todd_coxeter_certified_targets"][0]["tc_cosets"], 25)
        for job in mf["split_finiteness_jobs"]:
            self.assertTrue(job["verified_in_R"], f"Job {job['id']} failed R(2,5) verification!")

    def test_07_sos_pincer_exact_rational_square(self):
        rep = sos_pincer.run_cutting_plane_diagnostic()
        self.assertEqual(rep["baseline_lambda_exact"], "16/3")
        self.assertEqual(rep["baseline_l1_error"], 0.0)
        self.assertLessEqual(rep["distinct_V_R_images_in_supp_L"], 125)
        self.assertAlmostEqual(rep["remaining_gap"], 16.0 / 3.0 - 5.061238, places=5)

    def test_08_hww_dag_33_pc_rows_and_macros(self):
        rep = hww_dag.run_dag_analysis()
        self.assertEqual(rep["num_hww_generators"], 34)
        self.assertEqual(rep["num_pc_actor_memberships"], 33)
        self.assertEqual(len(rep["verified_macro_instantiations_on_g3_g4"]), 2)

    def test_09_calibrated_bbeam_solves_j1_at_narrow_width_512(self):
        cxx = shutil.which("c++") or shutil.which("g++")
        self.assertIsNotNone(cxx)
        with tempfile.TemporaryDirectory() as td:
            bin_p = pathlib.Path(td) / "bbeam"
            subprocess.run(
                [cxx, "-O3", "-std=c++17", "-pthread", str(ROOT / "engine" / "bbeam.cpp"), "-o", str(bin_p)],
                check=True,
            )
            r = subprocess.run(
                [str(bin_p), "--class", "3", "--word", target_net.J1_WORD,
                 "--beam", "512", "--steps", "32", "--maxlen", "56", "--threads", "2"],
                capture_output=True,
                text=True,
                check=True,
            )
            ver = subprocess.run(
                [sys.executable, "-O", str(ROOT / "verifier" / "verify_cert.py"),
                 "--target", target_net.J1_WORD],
                input=r.stdout,
                capture_output=True,
                text=True,
            )
            self.assertEqual(ver.returncode, 0, ver.stderr)
            self.assertIn("ACCEPTED", ver.stdout)


if __name__ == "__main__":
    unittest.main()
