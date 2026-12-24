#!/usr/bin/env python3
"""Unit & regression test suite for finiteness, research gems, engines, fleet §5a guards, and dashboard gating.

Covers:
  1-8. `Central33Collector`, `BF37AffineG4`, `SyllableCascade`, `W(B_2)` mirrors (`BabA` rot270),
       `forced_todd_coxeter_closes`, `sos_pincer`, `hww_dag`.
  9.   `bbeam` deterministic `--threads 1 --beam 512` J_1 solve + `(aaaaab)^5` dynamic full-match regression.
  10.  `c5bfs` batch CLI regressions: all 10 positive `regression.jobs` rows, all 5 negative `bad/*.jobs`
       files + missing file, `(ab)^20` conditional status (`SUCCESS-UNCONDITIONAL` beats `<=34` stop),
       and end-to-end `--emit-cert` verification via `verify_cert.py --c5-target`.
  11.  Single-alphabet boundary normalization (`abAB` / `xyXY` / rejection of mixed or invalid tokens).
  12.  `fleet.py` `AGENTS.md` §5a guards: half-free rounding refusal on `(8 cores, 2 free, 16G, 4G avail)`
       and `(12 cores, 3 free)`, 3 GB disk guard, `--max-share > 0.5` refusal, CI runner upper-half cap,
       strict `is_process_ours` path check, and `verify_meta_ownership` stale-PID refusal.
  13.  Single-source manifest preflight (including `82 = 84` `E_+^b E_+ = E_+ E_+^b` and `--max-root-len 5`)
       + sequential queue consumption across all 12 jobs without duplicates or starving tail J_2 jobs.
  14.  Atomic run-bound certificate lifecycle (`run_verified_job_lifecycle` + `dashboard.classify_job_display_state`):
       failed solver, rejected certificate, and rerun-after-success purging stale results.
"""
import json
import os
import pathlib
import shutil
import stat
import subprocess
import sys
import tempfile
import unittest

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "finiteness"))
sys.path.insert(0, str(ROOT / "verifier"))
sys.path.insert(0, str(ROOT / "fleet"))
sys.path.insert(0, str(ROOT / "dashboard"))

import dashboard  # noqa: E402
import fleet  # noqa: E402
import gems  # noqa: E402
import hww_dag  # noqa: E402
import sos_pincer  # noqa: E402
import target_net  # noqa: E402


class TestFinitenessAndGems(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.hww = target_net.HWWCollector()
        cls.c33 = gems.Central33Collector(cls.hww.rel)
        cls.cxx = shutil.which("c++") or shutil.which("g++")
        cls._tmpdir = tempfile.TemporaryDirectory()
        td = pathlib.Path(cls._tmpdir.name)
        cls.bbeam_bin = td / "bbeam"
        cls.c5bfs_bin = td / "c5bfs"
        subprocess.run(
            [cls.cxx, "-O3", "-std=c++17", "-Wall", "-Wextra", "-Werror", "-pthread",
             str(ROOT / "engine" / "bbeam.cpp"), "-o", str(cls.bbeam_bin)],
            check=True,
        )
        subprocess.run(
            [cls.cxx, "-O3", "-std=c++17", "-Wall", "-Wextra", "-Werror", "-pthread",
             str(ROOT / "engine" / "c5bfs.cpp"), "-o", str(cls.c5bfs_bin)],
            check=True,
        )

    @classmethod
    def tearDownClass(cls):
        cls._tmpdir.cleanup()

    def test_01_central33_basis_duality_conjugation_and_seven_mjs_q6_dichotomy(self):
        for idx, rt in enumerate(gems.BASIS_ROOTS_33):
            base, z = self.c33.collect(rt * 5)
            self.assertTrue(all(x == 0 for x in base), f"Basis root {rt}^5 not in N")
            expected = tuple(1 if q == idx else 0 for q in range(33))
            self.assertEqual(z, expected, f"Duality failed at slot {idx} ({rt})")
            prof_rt = self.c33.profile(rt * 5)
            # Regression (codex-2f29 #1 & gemini-6135 #2): ALL 32 basis fifths through length 6 vanish in Q_6!
            self.assertEqual(prof_rt["scalar_Q6"], 1 if idx == 32 else 0, f"Wrong Q_6 on {rt}^5")

        p_j2 = self.c33.profile(target_net.J2_WORD)
        p_conj = self.c33.profile(gems.free_red("abBBA" + target_net.J2_WORD + gems.inv_w("abBBA")))
        self.assertTrue(p_j2["in_R"])
        self.assertEqual(p_j2["z"], p_conj["z"])
        self.assertEqual(p_j2["scalar_Q6"], 0)

        # Compare all 139 primitive cyclic syllable types through cost 7 against burnside-star/score/Seven.mjs!
        types_by_cost = {i: [] for i in range(8)}

        def visit_types(syls, s):
            if syls and (len(syls) % 2 == 0):
                keep = True
                inv_syls = [w.swapcase()[::-1] for w in reversed(syls)]
                for idx_a, arr in enumerate((syls, inv_syls)):
                    for j in range(len(arr)):
                        rot = "".join(arr[j:] + arr[:j])
                        if rot < s or (idx_a == 0 and j > 0 and rot == s):
                            keep = False
                            break
                    if not keep:
                        break
                if keep:
                    types_by_cost[len(s)].append(s)
            choices = ("B", "b", "BB", "bb") if (len(syls) % 2 == 1) else ("A", "a", "AA", "aa")
            for a in choices:
                if len(s) + len(a) <= 7:
                    visit_types(syls + [a], s + a)

        visit_types([], "")
        self.assertEqual([len(types_by_cost[i]) for i in range(2, 8)], [2, 4, 5, 16, 32, 80])
        for cost in range(2, 7):
            for w in types_by_cost[cost]:
                self.assertEqual(self.c33.profile(w * 5)["scalar_Q6"], 0, f"Cost-{cost} relator {w}^5 != 0 in Q_6")

        expected_seven_select = (
            "AABABaB AABABab AABAbaB AABAbab AABaBAB AABaBAb AABaBab AABabAB AABabAb AABabab "
            "AAbABaB AAbABab AAbAbaB AAbAbab AAbaBAB AAbaBAb AAbaBaB AAbabAB AAbabAb AAbabaB "
            "ABABBAb ABABBab ABABabb ABAbABB ABAbAbb ABAbaBB ABAbabb ABAbbAb ABAbbaB ABAbbab "
            "ABBABab ABBAbaB ABBaBAb ABBaBab ABBabAb ABaBBAb ABaBBab ABaBabb ABabAbb ABabbAb"
        ).split()
        got_seven_select = [w for w in sorted(types_by_cost[7]) if self.c33.profile(w * 5)["scalar_Q6"] != 0]
        self.assertEqual(got_seven_select, expected_seven_select)

    def test_02_central33_profiles_on_comm_eplus_adjacent76_and_s1(self):
        eb = target_net.comm_w(target_net.E_PLUS, "b")
        comm_eplus = target_net.comm_w(eb, target_net.E_PLUS)
        prof_ce = self.c33.profile(comm_eplus)
        self.assertTrue(prof_ce["in_R"])
        self.assertEqual(prof_ce["light_lee"], 0)
        self.assertEqual(prof_ce["heavy_lee"], 0)

        u34 = target_net.ADJ76_U46[: -len(target_net.ADJ76_W12)]
        rel76 = gems.free_red(u34 + target_net.ADJ76_W12 + gems.inv_w(target_net.ADJ76_W12 + u34))
        prof76 = self.c33.profile(rel76)
        self.assertTrue(prof76["in_R"])
        self.assertEqual(prof76["scalar_Q6"], 0)
        self.assertGreater(prof76["light_lee"] + prof76["heavy_lee"], 0)

        s1_rel = gems.free_red(target_net.S1_LHS + gems.inv_w(target_net.S1_RHS))
        prof_s1 = self.c33.profile(s1_rel)
        self.assertTrue(prof_s1["in_R"])
        self.assertEqual(prof_s1["heavy_lee"], 11)
        self.assertEqual(prof_s1["scalar_Q6"], 0)

        pos_rel = gems.free_red(target_net.U_POS34 + gems.inv_w(target_net.V_POS29))
        prof_pos = self.c33.profile(pos_rel)
        self.assertTrue(prof_pos["in_R"])
        self.assertEqual(prof_pos["scalar_Q6"], 3)
        self.assertEqual(prof_pos["q4syl_pair"], [3, 3])

        # Off-diagonal Q_6 regression fixtures (codex-8e3d PR#34):
        # 1) ("ABabAb")^5 has q4syl_pair == [1, 0] and scalar_Q6 == 0 (NOT 2!)
        prof_ab6 = self.c33.profile("ABabAb" * 5)
        self.assertEqual(prof_ab6["q4syl_pair"], [1, 0])
        self.assertEqual(prof_ab6["scalar_Q6"], 0)
        # 2) 124-letter W_GAP from SyllableFiltrationAndPotentialAudit.cpp:1185-1197 has q4syl_pair == [4, 2]
        #    and raw scalar_Q6 == 2 != 0 (normalized (3 * 2) % 5 == 1, NOT 0 as (2*4+2)%5 falsely gave!)
        def pow_f2(u: str, e: int) -> str:
            return gems.free_red(u * e) if e >= 0 else gems.free_red(gems.inv_w(u) * (-e))

        v_star = [
            gems.free_red(pow_f2("Aba", -k) + pow_f2("b", -k) + "abA" + pow_f2("b", k - 1) + pow_f2("Aba", k + 1))
            for k in range(5)
        ]
        w_gap = gems.free_red(
            v_star[0] + gems.inv_w(v_star[3]) + gems.inv_w(v_star[0]) + v_star[1] + v_star[3]
            + gems.inv_w(v_star[1]) + v_star[3] + v_star[2] + gems.inv_w(v_star[1]) + v_star[2]
            + gems.inv_w(v_star[3]) + pow_f2(v_star[2], -2) + v_star[1]
        )
        self.assertEqual(len(w_gap), 124)
        prof_wgap = self.c33.profile(w_gap)
        self.assertTrue(prof_wgap["in_R"])
        self.assertEqual(prof_wgap["q4syl_pair"], [4, 2])
        self.assertEqual(prof_wgap["scalar_Q6"], 2)
        self.assertEqual((3 * prof_wgap["scalar_Q6"]) % 5, 1)

    def test_03_bf37_affine_g4_and_double_area_homomorphism(self):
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

        self.assertFalse(gems.BF37AffineG4.is_identity(target_net.J2_WORD))
        self.assertFalse(gems.BF37AffineG4.is_identity(target_net.W54_WORD))

    def test_04_wb2_mirror_aut_detection_and_all_7_inversions(self):
        self.assertEqual(gems.detect_mirror_aut(target_net.J1_WORD)[0], "aBAb")
        self.assertEqual(gems.detect_mirror_aut(target_net.J2_WORD)[0], "aBAb")
        w54_auts = [m for m, _ in gems.detect_all_mirror_auts(target_net.W54_WORD)]
        self.assertEqual(w54_auts, ["aBAb", "AbaB"])
        self.assertEqual([m for m, _ in gems.SIGNED_PERMS_WB2],
                         ["aBAb", "AbaB", "ABab", "baBA", "BAba", "bABa", "BabA"])
        for m4, _ in gems.SIGNED_PERMS_WB2:
            self.assertTrue(gems.is_valid_wb2_aut(m4))
            self.assertEqual(gems.free_red(gems.apply_wb2_aut(m4, "aAbB")), "")
        with self.assertRaises(ValueError):
            gems.apply_wb2_aut("BaAb", "ab")

    def test_05_neutral_step_syllable_cascade(self):
        w_exact = target_net.to_syl("ababababab" + "B" + ("Abb" * 5) + "b")
        self.assertEqual(len(w_exact), 16)
        red = gems.SyllableCascade.reduce_via_neutral_cascade(w_exact)
        self.assertEqual(red, [])

    def test_06_todd_coxeter_soundness_and_target_net_manifest(self):
        comm_uv = [2, 3, 0, 1]
        inv_comm = [3, 2, 1, 0]
        rel_uvu = inv_comm + [2] + comm_uv + [0]
        rel_uvv = inv_comm + [3] + comm_uv + [1]
        ok, n_cos = target_net.forced_todd_coxeter_closes([rel_uvu, rel_uvv], max_cosets=1000)
        self.assertTrue(ok)
        self.assertEqual(n_cos, 25)

        ok_free, _ = target_net.forced_todd_coxeter_closes([], max_cosets=400)
        self.assertFalse(ok_free)

        mf = target_net.build_manifest(self.hww, tc_scan=True)
        self.assertGreaterEqual(len(mf["split_finiteness_jobs"]), 8)
        self.assertGreaterEqual(len(mf["v_todd_coxeter_certified_targets"]), 1)
        self.assertEqual(mf["v_todd_coxeter_certified_targets"][0]["tc_cosets"], 25)
        for job in mf["split_finiteness_jobs"]:
            self.assertTrue(job["verified_in_R"], f"Job {job['id']} failed R(2,5) verification!")
            self.assertIn("would_prove", job)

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
        self.assertGreaterEqual(len(rep["verified_macro_instantiations_on_g3_g4"]), 5)

    def test_09_bbeam_aaaaab5_full_match_regression_and_deterministic_j1(self):
        # Regression (codex-2f29): default --max-trie-p 5 dynamic periodic detector MUST collapse (aaaaab)^5 in 1 step!
        w30 = "aaaaab" * 5
        for extra_flags, expect_substr in [
            (["--no-mirror"], "via 1 fifth-power steps"),
            ([], "ACCEPTED ["),
        ]:
            r30 = subprocess.run(
                [str(self.bbeam_bin), "--class", "3", *extra_flags, "--word", w30,
                 "--beam", "10", "--steps", "1", "--maxlen", "30", "--threads", "1"],
                capture_output=True, text=True, check=True,
            )
            v30 = subprocess.run(
                [sys.executable, "-O", str(ROOT / "verifier" / "verify_cert.py"), "--target", w30],
                input=r30.stdout, capture_output=True, text=True,
            )
            self.assertEqual(v30.returncode, 0, v30.stderr)
            self.assertIn(expect_substr, v30.stdout)

        # Reject mixed alphabet and negative --zeta in bbeam CLI cleanly (exit 2)
        r_bad = subprocess.run(
            [str(self.bbeam_bin), "--class", "3", "--word", "abxY", "--threads", "1"],
            capture_output=True, text=True,
        )
        self.assertEqual(r_bad.returncode, 2)
        r_neg_zeta = subprocess.run(
            [str(self.bbeam_bin), "--class", "3", "--word", "aaaaa", "--zeta", "-0.5", "--threads", "1"],
            capture_output=True, text=True,
        )
        self.assertEqual(r_neg_zeta.returncode, 2)

        # Explicit --mirror-aut selection (codex-8e3d): AbaB rejects non-tau_a target bbbbb, accepts W_54
        r_bad_mir = subprocess.run(
            [str(self.bbeam_bin), "--class", "3", "--word", "bbbbb", "--mirror-aut", "AbaB", "--threads", "1"],
            capture_output=True, text=True,
        )
        self.assertEqual(r_bad_mir.returncode, 2)
        r_w54_tauA = subprocess.run(
            [str(self.bbeam_bin), "--class", "3", "--word", target_net.W54_WORD, "--mirror-aut", "AbaB",
             "--beam", "8", "--steps", "1", "--maxlen", "64", "--threads", "1"],
            capture_output=True, text=True,
        )
        self.assertIn(r_w54_tauA.returncode, (0, 1))

        # Regression (gemini-6135 A.1): --mode bidir-conj --light-only must reject disjoint heavy Central33 fibers!
        r_disjoint_heavy = subprocess.run(
            [str(self.bbeam_bin), "--class", "3", "--mode", "bidir-conj", "--light-only",
             "--word", target_net.J2_WORD, "--word-b", "ABaBabb" * 5, "--threads", "1"],
            capture_output=True, text=True,
        )
        self.assertEqual(r_disjoint_heavy.returncode, 2)
        self.assertIn("disjoint heavy Central33 fibers", r_disjoint_heavy.stderr)

        # Regression (gemini-6135 A.2): wrap-around collapse (ab)^5 (Ab)^5 a^5 (Ab)^-5 -> a^5 -> "" in 2 steps!
        w_wrap = ("ab" * 5) + ("Ab" * 5) + "aaaaa" + ("Ba" * 5)
        r_wrap = subprocess.run(
            [str(self.bbeam_bin), "--class", "3", "--no-mirror", "--word", w_wrap,
             "--beam", "8", "--steps", "3", "--maxlen", "40", "--threads", "1"],
            capture_output=True, text=True, check=True,
        )
        v_wrap = subprocess.run(
            [sys.executable, "-O", str(ROOT / "verifier" / "verify_cert.py"), "--target", w_wrap],
            input=r_wrap.stdout, capture_output=True, text=True,
        )
        self.assertEqual(v_wrap.returncode, 0, v_wrap.stderr)

        # Deterministic 1-thread narrow-width J_1 solve
        r_j1 = subprocess.run(
            [str(self.bbeam_bin), "--class", "3", "--word", target_net.J1_WORD,
             "--beam", "512", "--steps", "32", "--maxlen", "56", "--threads", "1"],
            capture_output=True, text=True, check=True,
        )
        v_j1 = subprocess.run(
            [sys.executable, "-O", str(ROOT / "verifier" / "verify_cert.py"), "--target", target_net.J1_WORD],
            input=r_j1.stdout, capture_output=True, text=True,
        )
        self.assertEqual(v_j1.returncode, 0, v_j1.stderr)

    def test_10_c5bfs_batch_parser_regressions_and_verified_cert(self):
        # 1) Port all 10 positive fixtures from #808 regression.jobs
        pos_jobs = (
            "alias 40 100 xY\n"
            "plain 40 100 aB\n"
            "comm 40 100 xyXY\n"
            "commAB 40 100 abAB\n"
            "j2ab 38 1 AABabbabAbbABaabABABaBBabAbABababABBABaBab\n"
            "j2xy 38 1 XXYxyyxyXyyXYxxyXYXYxYYxyXyXYxyxyXYYXYxYxy\n"
            "empty 40 100 aA\n"
            "short 40 100 ababababab\n"
            "long 40 400 abababababababababababababababababababab\n"
            "above 30 400 abababababababababababababababababababab\n"
        )
        with tempfile.TemporaryDirectory() as td:
            td_p = pathlib.Path(td)
            jf = td_p / "regression.jobs"
            jf.write_text(pos_jobs, encoding="utf-8")
            r = subprocess.run(
                [str(self.c5bfs_bin), "--mode", "unconditional", "--threads", "1", "--jobs", str(jf)],
                capture_output=True, text=True, check=True,
            )
            by_name = {}
            for ln in r.stdout.splitlines():
                if ln.startswith("RESULT "):
                    parts = ln.split()
                    by_name[parts[1]] = ln
            self.assertEqual(len(by_name), 10)
            self.assertIn("NOT-IN-K", by_name["alias"])
            self.assertIn("NOT-IN-K", by_name["plain"])
            self.assertIn("NOT-IN-K", by_name["comm"])
            self.assertIn("NOT-IN-K", by_name["commAB"])
            self.assertIn("start=36 cap=38 LIMIT", by_name["j2ab"])
            self.assertIn("start=36 cap=38 LIMIT", by_name["j2xy"])
            # j2ab and j2xy MUST have the exact same canonical digit string!
            c_ab = [t for t in by_name["j2ab"].split() if t.startswith("canon=")][0]
            c_xy = [t for t in by_name["j2xy"].split() if t.startswith("canon=")][0]
            self.assertEqual(c_ab, c_xy)
            self.assertIn("SUCCESS-UNCONDITIONAL", by_name["empty"])
            self.assertIn("SUCCESS-UNCONDITIONAL", by_name["short"])
            self.assertIn("SUCCESS-UNCONDITIONAL", by_name["long"])
            self.assertIn("START-ABOVE-CAP", by_name["above"])

            # 2) Port all 5 negative batch fixtures from #808 exhaustive/bad/*.jobs + missing file
            bad_payloads = [
                "wide 99999 100 abAB\n",
                "j 40 100aA aB\n",
                "mixed 40 100 abxY\n",
                "missing 40 100\naA 40 100 aB\nafter 40 100 abAB\n",
                "zero 40 100 0\n",
                "\n   \n",
            ]
            for idx, bp in enumerate(bad_payloads):
                bf = td_p / f"bad_{idx}.jobs"
                bf.write_text(bp, encoding="utf-8")
                rb = subprocess.run(
                    [str(self.c5bfs_bin), "--mode", "unconditional", "--threads", "1", "--jobs", str(bf)],
                    capture_output=True, text=True,
                )
                self.assertEqual(rb.returncode, 2, f"bad_{idx} should exit 2")
                self.assertNotIn("RESULT ", rb.stdout)

            r_missing = subprocess.run(
                [str(self.c5bfs_bin), "--mode", "unconditional", "--threads", "1", "--jobs", str(td_p / "nope.jobs")],
                capture_output=True, text=True,
            )
            self.assertEqual(r_missing.returncode, 2)

            # 3) Status regression (codex-8e3d §3) & end-to-end C5BFS certificate replay (claude-7c94 #2):
            # On (ab)^20 at cap 40, BOTH unconditional and conditional (--m 5) modes must find SUCCESS-UNCONDITIONAL!
            long_jf = td_p / "long.jobs"
            long_word = "abababababababababababababababababababab"
            long_jf.write_text(f"long 40 400 {long_word}\n", encoding="utf-8")
            cert_p = td_p / "long.c5.cert"
            ru = subprocess.run(
                [str(self.c5bfs_bin), "--mode", "unconditional", "--threads", "1",
                 "--jobs", str(long_jf), "--emit-cert", str(cert_p)],
                capture_output=True, text=True, check=True,
            )
            self.assertIn("SUCCESS-UNCONDITIONAL", ru.stdout)
            vc_res = subprocess.run(
                [sys.executable, "-O", str(ROOT / "verifier" / "verify_cert.py"),
                 "--c5-target", long_word, str(cert_p)],
                capture_output=True, text=True,
            )
            self.assertEqual(vc_res.returncode, 0, vc_res.stderr)
            self.assertIn("ACCEPTED [C5BFS_UNCOND]", vc_res.stdout)

            rc = subprocess.run(
                [str(self.c5bfs_bin), "--mode", "conditional", "--m", "5", "--threads", "1", "--jobs", str(long_jf)],
                capture_output=True, text=True, check=True,
            )
            self.assertIn("SUCCESS-UNCONDITIONAL", rc.stdout)

            # 4) --emit-cert safety regressions (codex-8e3d #5 & codex-2f29):
            #    (a) multi-job batch file with single --emit-cert path MUST exit 2 instead of truncating first proof;
            #    (b) missing parent directory for --emit-cert MUST exit 2 (never exit 0)!
            two_jf = td_p / "two.jobs"
            two_jf.write_text("one 40 400 ababababab\ntwo 40 400 aA\n", encoding="utf-8")
            r_two_cert = subprocess.run(
                [str(self.c5bfs_bin), "--mode", "unconditional", "--threads", "1",
                 "--jobs", str(two_jf), "--emit-cert", str(td_p / "two.cert")],
                capture_output=True, text=True,
            )
            self.assertEqual(r_two_cert.returncode, 2)
            self.assertIn("single-job", r_two_cert.stderr)

            r_bad_dir = subprocess.run(
                [str(self.c5bfs_bin), "--mode", "unconditional", "--threads", "1",
                 "--jobs", str(long_jf), "--emit-cert", str(td_p / "no_such_parent_dir" / "out.cert")],
                capture_output=True, text=True,
            )
            self.assertEqual(r_bad_dir.returncode, 2)

            # (c) LIMIT / non-collapsing run MUST unlink any pre-existing stale --emit-cert file (gemini-6135 PR#31 #2),
            #     AND enforce hard maxStates bound (states=2 on maxStates=2, codex-2f29 PR#44 nonblocking #1)!
            self.assertTrue(cert_p.exists())
            lim_jf = td_p / "j2_lim.jobs"
            lim_jf.write_text("j2ab 64 2 AABabbabAbbABaabABABaBBabAbABababABBABaBab\n", encoding="utf-8")
            r_lim = subprocess.run(
                [str(self.c5bfs_bin), "--mode", "unconditional", "--exact-p", "--threads", "1",
                 "--jobs", str(lim_jf), "--emit-cert", str(cert_p)],
                capture_output=True, text=True, check=True,
            )
            self.assertIn("LIMIT states=2 ", r_lim.stdout)
            self.assertFalse(cert_p.exists())

            # (d) Path-aliasing and directory/nonregular protections on --emit-cert (codex-8e3d PR#41 #1 & codex-2f29 PR#44 #3):
            alias_jf = td_p / "alias_input.jobs"
            alias_orig = "one 40 400 aB\n"
            alias_jf.write_text(alias_orig, encoding="utf-8")
            for alias_arg in (str(alias_jf), str(td_p / "." / "alias_input.jobs")):
                r_alias = subprocess.run(
                    [str(self.c5bfs_bin), "--mode", "unconditional", "--threads", "1",
                     "--jobs", str(alias_jf), "--emit-cert", alias_arg],
                    capture_output=True, text=True,
                )
                self.assertEqual(r_alias.returncode, 2)
                self.assertTrue(alias_jf.is_file(), "c5bfs deleted --jobs file when --emit-cert aliased it!")
                self.assertEqual(alias_jf.read_text(encoding="utf-8"), alias_orig)

            tel_alias = td_p / "tel.jsonl"
            r_tel_alias = subprocess.run(
                [str(self.c5bfs_bin), "--mode", "unconditional", "--threads", "1",
                 "--jobs", str(alias_jf), "--telemetry", str(tel_alias), "--emit-cert", str(tel_alias)],
                capture_output=True, text=True,
            )
            self.assertEqual(r_tel_alias.returncode, 2)

            empty_dir = td_p / "keep_empty_dir"
            empty_dir.mkdir()
            r_dir_dest = subprocess.run(
                [str(self.c5bfs_bin), "--mode", "unconditional", "--threads", "1",
                 "--jobs", str(alias_jf), "--emit-cert", str(empty_dir)],
                capture_output=True, text=True,
            )
            self.assertEqual(r_dir_dest.returncode, 2)
            self.assertTrue(empty_dir.is_dir(), "c5bfs deleted an empty directory passed to --emit-cert!")

            # (e) Pairwise role-aliasing across --jobs / --table / --telemetry EVEN WITHOUT --emit-cert,
            #     plus exact states<=maxStates terminal reporting (codex-2f29 PR#51 #1 & nonblocking #1):
            jobsb = td_p / "jobsb"
            jobsb_bytes = b"probe 10 5 b\n"
            jobsb.write_bytes(jobsb_bytes)
            r_tab_alias = subprocess.run(
                [str(self.c5bfs_bin), "--threads", "1", "--jobs", str(jobsb),
                 "--table", str(td_p / "." / "jobsb"), "--mode", "conditional", "--m", "5"],
                capture_output=True, text=True,
            )
            self.assertEqual(r_tab_alias.returncode, 2)
            self.assertEqual(jobsb.read_bytes(), jobsb_bytes, "c5bfs overwrote --jobs file via --table alias!")

            jobsc = td_p / "jobsc"
            jobsc_bytes = ("p 42 2 " + ("ab" * 20) + "\n").encode("utf-8")
            jobsc.write_bytes(jobsc_bytes)
            proof_c = td_p / "proof_c.cert"
            r_tel_jobs_alias = subprocess.run(
                [str(self.c5bfs_bin), "--threads", "1", "--jobs", str(jobsc),
                 "--telemetry", str(td_p / "." / "jobsc"), "--emit-cert", str(proof_c)],
                capture_output=True, text=True,
            )
            self.assertEqual(r_tel_jobs_alias.returncode, 2)
            self.assertEqual(jobsc.read_bytes(), jobsc_bytes, "c5bfs appended telemetry JSON into --jobs file!")
            self.assertFalse(proof_c.exists())

            # Terminal collapse on maxStates=2 must report states=2 (never states=3 > maxStates)!
            r_ms2 = subprocess.run(
                [str(self.c5bfs_bin), "--mode", "unconditional", "--threads", "1",
                 "--jobs", str(jobsc), "--emit-cert", str(proof_c)],
                capture_output=True, text=True, check=True,
            )
            self.assertIn("SUCCESS-UNCONDITIONAL states=2 ", r_ms2.stdout)
            self.assertTrue(proof_c.is_file())

            # Trailing incomplete option (e.g. `--emit-cert` with no path) MUST exit 2 (codex-8e3d PR#57 #2)!
            r_inc = subprocess.run(
                [str(self.c5bfs_bin), "--mode", "unconditional", "--threads", "1",
                 "--jobs", str(jobsc), "--emit-cert"],
                capture_output=True, text=True,
            )
            self.assertEqual(r_inc.returncode, 2)

            # (f) Damaged --table cache integrity & HWW-recollection check (codex-8e3d PR#57 #1):
            lit_jf = td_p / "lit_j2.jobs"
            lit_jf.write_text("j 36 10000 aabABABaBBabAbABababABBABaBabAABabbabAbbAB\n", encoding="utf-8")
            tiny_tab = td_p / "tiny.bin"
            r_t1 = subprocess.run(
                [str(self.c5bfs_bin), "--threads", "1", "--mode", "conditional", "--m", "5",
                 "--table", str(tiny_tab), "--jobs", str(lit_jf)],
                capture_output=True, text=True, check=True,
            )
            self.assertIn("EXHAUSTED-CONDITIONAL-GRAPH states=13 expanded=13", r_t1.stdout)
            # Clean cached reload must produce identical exhausted result
            r_t2 = subprocess.run(
                [str(self.c5bfs_bin), "--threads", "1", "--mode", "conditional", "--m", "5",
                 "--table", str(tiny_tab), "--jobs", str(lit_jf)],
                capture_output=True, text=True, check=True,
            )
            self.assertIn("EXHAUSTED-CONDITIONAL-GRAPH states=13 expanded=13", r_t2.stdout)

            # Flip 1 bit in cached payload (offset 34888 + 16 header bytes = 34904, or offset 34888 directly) -> MUST exit 2!
            orig_tab_bytes = tiny_tab.read_bytes()
            for flip_off in (34888, 34904):
                if flip_off < len(orig_tab_bytes):
                    corrupted = bytearray(orig_tab_bytes)
                    corrupted[flip_off] ^= 2
                    tiny_tab.write_bytes(bytes(corrupted))
                    r_cor = subprocess.run(
                        [str(self.c5bfs_bin), "--threads", "1", "--mode", "conditional", "--m", "5",
                         "--table", str(tiny_tab), "--jobs", str(lit_jf)],
                        capture_output=True, text=True,
                    )
                    self.assertEqual(r_cor.returncode, 2, f"corrupted table at {flip_off} was not rejected!")
                    self.assertNotIn("SUCCESS-CONDITIONAL-T", r_cor.stdout)

            # (g) Exercise semantic validation past the checksum gate. Match
            # C5BFSTB2 on a pristine file before generating any test mutation.
            import struct
            _, depth, count, checksum = struct.unpack_from("=4Q", orig_tab_bytes)
            rows = list(struct.iter_unpack("=2Q", orig_tab_bytes[32:]))
            self.assertEqual(len(rows), count)

            def mix64(x):
                x = (x ^ (x >> 32)) * 0x9E3779B97F4A7C15 & 0xFFFFFFFFFFFFFFFF
                x = (x ^ (x >> 29)) * 0xBF58476D1CE4E5B9 & 0xFFFFFFFFFFFFFFFF
                return x ^ (x >> 32)

            def digest(entries):
                acc = mix64(0x9E3779B97F4A7C15 ^ depth ^ (count << 8))
                for i, (h, hw) in enumerate(entries, 1):
                    acc = mix64(mix64(acc ^ h) ^ hw ^ i)
                return acc

            self.assertEqual(digest(rows), checksum)

            def semantic_rejection(entries):
                data = bytearray(orig_tab_bytes[:32])
                struct.pack_into("=Q", data, 24, digest(entries))
                for row in entries:
                    data.extend(struct.pack("=2Q", *row))
                tiny_tab.write_bytes(data)
                result = subprocess.run(r_t2.args, capture_output=True, text=True)
                self.assertEqual(result.returncode, 2, result.stdout)
                self.assertIn("HWW key/payload/completeness", result.stderr)

            dup = rows.copy()
            dup[1] = dup[0]
            semantic_rejection(dup)

            # Preserve strict ordering, every HWW key and the full set of
            # payloads. Only recomputing the association catches this swap.
            mask = (1 << 48) - 1
            swap = rows.copy()
            i = next(i for i in range(1, count - 2)
                     if rows[i-1][0] < rows[i][0] < rows[i+1][0] < rows[i+2][0]
                     and all((rows[k][1] & 15) >= 3 for k in (i, i+1)))
            for a, b in ((i, i+1), (i+1, i)):
                swap[a] = (rows[a][0], (rows[a][1] & ~mask) | (rows[b][1] & mask))
            self.assertNotEqual(swap, rows)
            self.assertEqual(swap, sorted(swap))
            semantic_rejection(swap)

            # (h) Case-insensitive non-existing output collision `--table test3 --telemetry TEST3` (codex-2f29 PR#66):
            ci_t_lo = td_p / "test3_ci"
            ci_t_hi = td_p / "TEST3_CI"
            probe_ci = td_p / ".ci_probe"
            probe_ci.write_text("x", encoding="utf-8")
            is_fs_case_insensitive = (td_p / ".CI_PROBE").exists()
            probe_ci.unlink()
            r_ci = subprocess.run(
                [str(self.c5bfs_bin), "--threads", "1", "--mode", "conditional", "--m", "5",
                 "--jobs", str(jobsc), "--table", str(ci_t_lo), "--telemetry", str(ci_t_hi)],
                capture_output=True, text=True,
            )
            if is_fs_case_insensitive:
                self.assertEqual(r_ci.returncode, 2)
                self.assertFalse(ci_t_lo.exists())
            else:
                self.assertEqual(r_ci.returncode, 0)
                self.assertEqual(ci_t_lo.stat().st_size, len(orig_tab_bytes))

    def test_11_single_alphabet_boundary_normalization_regressions(self):
        # Regression (codex-8e3d §2): HWWCollector.is_trivial('xY') must be False (not True!),
        # and aut_compress_orbit on j2xy must match j2ab (36 syllables, non-empty)!
        self.assertFalse(self.hww.is_trivial("xY"))
        self.assertFalse(self.hww.is_trivial("aB"))
        j2ab = "AABabbabAbbABaabABABaBBabAbABababABBABaBab"
        j2xy = "XXYxyyxyXyyXYxxyXYXYxYYxyXyXYxyxyXYYXYxYxy"
        dig_ab, _, orb_ab = target_net.aut_compress_orbit(j2ab, max_nodes=32)
        dig_xy, _, orb_xy = target_net.aut_compress_orbit(j2xy, max_nodes=32)
        self.assertEqual(len(dig_ab), 36)
        self.assertEqual(dig_ab, dig_xy)
        self.assertEqual(orb_ab, orb_xy)
        # Regression (codex-2f29): aut_compress_orbit scores upon discovery and enforces max_nodes inside loop!
        dig_1122, _f2_1122, orb_1122 = target_net.aut_compress_orbit("abababAABB", max_nodes=120)
        self.assertEqual(dig_1122, "1122")
        self.assertLessEqual(len(orb_1122), 120)
        for bad in ("abxY", "0", "a B"):
            with self.assertRaises(ValueError):
                self.hww.is_trivial(bad)
            with self.assertRaises(ValueError):
                target_net.aut_compress_orbit(bad)

    def test_12_fleet_section5a_budget_disk_and_ownership_guards(self):
        # 1) Mocked probe from codex-2f29: 8 cores, 2 free, 16 GiB RAM, 4 available -> MUST REFUSE!
        h_2f29 = {
            "reachable": True, "bins_ready": True, "disk_avail_gb": 50.0,
            "nproc": 8, "free_cores_est": 2, "mem_total_gb": 16.0, "mem_avail_gb": 4.0,
            "ci_runner_active": False, "processes": [],
        }
        ok, reason, slots = fleet.compute_host_slot_budget(h_2f29, max_share=0.5)
        self.assertFalse(ok, reason)
        self.assertEqual(slots, [])

        # 2) Mocked probe from codex-2127: 12 cores, 3 free (half = 1 < 2) -> MUST REFUSE (no rounding up to 2)!
        h_3free = {
            "reachable": True, "bins_ready": True, "disk_avail_gb": 50.0,
            "nproc": 12, "free_cores_est": 3, "mem_total_gb": 32.0, "mem_avail_gb": 20.0,
            "ci_runner_active": False, "processes": [],
        }
        ok3, _, _ = fleet.compute_host_slot_budget(h_3free, max_share=0.5)
        self.assertFalse(ok3)

        # 3) Free disk < 3.0 GB -> MUST REFUSE!
        h_low_disk = {
            "reachable": True, "bins_ready": True, "disk_avail_gb": 2.95,
            "nproc": 48, "free_cores_est": 40, "mem_total_gb": 94.0, "mem_avail_gb": 80.0,
            "ci_runner_active": False, "processes": [],
        }
        ok_d, reason_d, _ = fleet.compute_host_slot_budget(h_low_disk, max_share=0.5)
        self.assertFalse(ok_d)
        self.assertIn("disk", reason_d)

        # Exact unrounded KiB boundary guards (codex-8e3d PR#34):
        # 3,145,727 KiB (< 3 GiB = 3,145,728 KiB, even though round(..., 2) == 3.00) -> MUST REFUSE!
        h_kib_disk = {
            "reachable": True, "bins_ready": True,
            "disk_avail_kib": 3145727, "disk_avail_gb": 3145727 / 1048576.0,
            "nproc": 48, "free_cores_est": 40,
            "mem_total_kib": 98566144, "mem_avail_kib": 83886080,
            "mem_total_gb": 94.0, "mem_avail_gb": 80.0,
            "ci_runner_active": False, "processes": [],
        }
        self.assertFalse(fleet.compute_host_slot_budget(h_kib_disk, max_share=0.5)[0])
        self.assertFalse(fleet.check_stage_host_guard(h_kib_disk)[0])

        # 8,388,607 KiB available on 33,554,432 KiB (32 GiB) (< 25% = 8,388,608 KiB, though round(..., 1) == 8.0) -> MUST REFUSE!
        h_kib_mem = {
            "reachable": True, "bins_ready": True,
            "disk_avail_kib": 41943040, "disk_avail_gb": 40.0,
            "nproc": 32, "free_cores_est": 24,
            "mem_total_kib": 33554432, "mem_avail_kib": 8388607,
            "mem_total_gb": 32.0, "mem_avail_gb": 8388607 / 1048576.0,
            "ci_runner_active": False, "processes": [],
        }
        self.assertFalse(fleet.compute_host_slot_budget(h_kib_mem, max_share=0.5)[0])
        self.assertFalse(fleet.check_stage_host_guard(h_kib_mem)[0])
        with self.assertRaises(ValueError):
            fleet.compute_host_slot_budget(h_low_disk, max_share=0.95)

        # 5) CI runner online on 48-core big -> total cores <= 8, pinned strictly in upper half [24..47],
        #    AND cumulative repeat launches deduct existing burnside-compute cores (codex-2f29 #4, codex-8e3d #2)!
        self.assertEqual(fleet.dedupe_hosts(["big", "mega", "big", " mega ", ""]), ["big", "mega"])
        h_ci = {
            "reachable": True, "bins_ready": True, "disk_avail_gb": 40.0,
            "nproc": 48, "free_cores_est": 44, "mem_total_gb": 94.0, "mem_avail_gb": 80.0,
            "ci_runner_active": True, "processes": [],
        }
        ok_ci, _, slots_ci = fleet.compute_host_slot_budget(h_ci, max_share=0.5)
        self.assertTrue(ok_ci)
        self.assertLessEqual(sum(s["cores"] for s in slots_ci), 8)
        for s in slots_ci:
            for c in fleet.parse_core_list(s["core_range"], 48):
                self.assertGreaterEqual(c, 24)

        # Cumulative CI reproduction: existing burnside-compute affinity 40-47 already consumes all 8 CI cores -> REFUSE!
        h_ci_already_8 = {
            "reachable": True, "bins_ready": True, "disk_avail_gb": 40.0,
            "nproc": 48, "free_cores_est": 40, "mem_total_gb": 94.0, "mem_avail_gb": 80.0,
            "ci_runner_active": True,
            "processes": [{"ours": True, "affinity": "40-47", "cpu_pct": 800.0}],
        }
        ok_ci8, reason_ci8, slots_ci8 = fleet.compute_host_slot_budget(h_ci_already_8, max_share=0.5)
        self.assertFalse(ok_ci8, reason_ci8)
        self.assertEqual(slots_ci8, [])

        # Partial CI reservation (44-47 = 4 cores active) -> allows at most 4 new cores (40-43), never 8!
        h_ci_partial_4 = dict(h_ci_already_8, processes=[{"ours": True, "affinity": "44-47", "cpu_pct": 400.0}])
        ok_ci4, _, slots_ci4 = fleet.compute_host_slot_budget(h_ci_partial_4, max_share=0.5)
        self.assertTrue(ok_ci4)
        self.assertEqual(sum(s["cores"] for s in slots_ci4), 4)

        # Stage guard refuses below 25% CPU/RAM floor AND refuses when cumulative 8 CI cores are already held!
        ok_stg, _, _ = fleet.check_stage_host_guard(h_2f29)
        self.assertFalse(ok_stg)
        self.assertFalse(fleet.check_stage_host_guard(h_ci_already_8)[0])

        lcmd = fleet.build_remote_launch_command(
            "j_test", "j_test-123-0", "unit-123", {"cores": 4, "core_range": "44-47", "mem_gb": 6},
            {"id": "j_test", "claim": {"mode": "collapse", "max_root_len": 0, "target": "aaaaa"}},
        )
        self.assertIn("jobs/j_test.j_test-123-0.spec.json", lcmd)
        self.assertIn("locked_reserve_and_spawn", lcmd)
        self.assertIn("--require-reservation", lcmd)
        # Spec write must happen INSIDE the host-locked Python block, NEVER before acquiring the lock!
        self.assertNotIn("cat > ", lcmd)

        # Round-3 host-lock eligibility regressions (codex-8e3d PR#41 #2, #4, #5 & codex-2f29 PR#44 #2):
        sp_lock = {"id": "j_same", "claim": {"mode": "collapse", "max_root_len": 0, "target": "aaaaa"}}
        # (a) Planned 12-17 slot when CI came online before lock -> REFUSED (12-17 not in [24..47])!
        self.assertFalse(
            fleet.check_locked_launch_eligibility(
                h_ci, sp_lock, {"cores": 6, "core_range": "12-17", "mem_gb": 10}, max_share=0.5
            )[0]
        )
        # (b) Unrelated userland pinned computation in all_pinned_cores (40-43) -> REFUSES overlapping 40-43 slot!
        h_unrel_pin = dict(h_ci, ci_runner_active=False, all_pinned_cores=[40, 41, 42, 43])
        self.assertFalse(
            fleet.check_locked_launch_eligibility(
                h_unrel_pin, sp_lock, {"cores": 4, "core_range": "40-43", "mem_gb": 10}, max_share=0.5
            )[0]
        )
        # (c) Two controllers starting same job ID `j_same` on disjoint cores (36-41 already live, second wants 24-35)
        #     -> REFUSED even with rerun_finished=True!
        h_dup_job = {
            "reachable": True, "bins_ready": True, "disk_avail_gb": 48.0,
            "nproc": 48, "free_cores_est": 42, "mem_total_gb": 96.0, "mem_avail_gb": 81.0,
            "ci_runner_active": False, "processes": [],
            "job_metas": {"j_same": {"job": "j_same", "state": "RUNNING", "live": True, "core_range": "36-41", "mem_gb": 10}},
        }
        self.assertFalse(
            fleet.check_locked_launch_eligibility(
                h_dup_job, sp_lock, {"cores": 12, "core_range": "24-35", "mem_gb": 20},
                max_share=0.5, rerun_finished=True,
            )[0]
        )
        # (d) Valid second worker on CI host (76 GiB avail, 2 x (4c, 19G)) & non-CI host (44 free -> 33 free, 2 x 11c)
        #     -> ACCEPTED against unsplit remaining capacity (no double integer-division loss)!
        h_ci_second = {
            "reachable": True, "bins_ready": True, "disk_avail_gb": 48.0,
            "nproc": 48, "free_cores_est": 40, "mem_total_gb": 96.0, "mem_avail_gb": 76.0,
            "ci_runner_active": True,
            "processes": [{"ours": True, "affinity": "44-47", "cpu_pct": 400.0, "mem_pct": 0.2}],
            "job_metas": {"j_first": {"job": "j_first", "state": "RUNNING", "live": True, "core_range": "44-47", "mem_gb": 19}},
        }
        sp_second = {"id": "j_second", "claim": {"mode": "collapse", "max_root_len": 0, "target": "bbbbb"}}
        self.assertTrue(
            fleet.check_locked_launch_eligibility(
                h_ci_second, sp_second, {"cores": 4, "core_range": "40-43", "mem_gb": 19}, max_share=0.5
            )[0]
        )
        h_nonci_second = {
            "reachable": True, "bins_ready": True, "disk_avail_gb": 48.0,
            "nproc": 48, "free_cores_est": 33, "mem_total_gb": 96.0, "mem_avail_gb": 76.0,
            "ci_runner_active": False,
            "processes": [{"ours": True, "affinity": "37-47", "cpu_pct": 1100.0, "mem_pct": 0.2}],
            "job_metas": {"j_first": {"job": "j_first", "state": "RUNNING", "live": True, "core_range": "37-47", "mem_gb": 19}},
        }
        self.assertTrue(
            fleet.check_locked_launch_eligibility(
                h_nonci_second, sp_second, {"cores": 11, "core_range": "26-36", "mem_gb": 19}, max_share=0.5
            )[0]
        )

        # Cumulative RAM deduction: if existing live meta already reserved 40G on 94G host (avail 48G),
        # non_our_avail <= 48G -> floor(48*0.5) - 40 <= 0 -> MUST REFUSE additional launch!
        h_ram_sat = {
            "reachable": True, "bins_ready": True, "disk_avail_gb": 40.0,
            "nproc": 48, "free_cores_est": 40, "mem_total_gb": 94.0, "mem_avail_gb": 48.0,
            "ci_runner_active": False, "processes": [],
            "job_metas": {"j_active": {"job": "j_active", "state": "RUNNING", "live": True, "core_range": "44-47", "mem_gb": 40}},
        }
        ok_rsat, _, _ = fleet.compute_host_slot_budget(h_ram_sat, max_share=0.5)
        self.assertFalse(ok_rsat)

        # (e) Idle reservation CPU accounting regression (codex-2f29 PR#51 #3):
        # 24 busy foreign cores (`free_cores_est=24`), plus 8 idle reserved cores (`40-47`, `processes=[]`):
        # must credit 0 measured CPU to our idle reservation -> half of 24 = 12 minus 8 reserved = 4 cores (NEVER 8)!
        h_idle_res = {
            "reachable": True, "bins_ready": True, "nproc": 48, "load1": 24, "total_cpu_pct": 2400,
            "free_cores_est": 24, "mem_avail_gb": 80, "mem_total_gb": 96, "disk_avail_gb": 50,
            "ci_runner_active": False, "processes": [], "all_pinned_cores": list(range(40, 48)),
            "job_metas": {"a": {"live": True, "state": "RUNNING", "core_range": "40-47", "mem_gb": 6}},
        }
        ok_ir, _, cap_ir = fleet.compute_host_unsplit_capacity(h_idle_res, max_share=0.5)
        self.assertTrue(ok_ir)
        self.assertEqual(cap_ir["budget_cores"], 4)
        ok_irs, _, slots_ir = fleet.compute_host_slot_budget(h_idle_res, max_share=0.5)
        self.assertTrue(ok_irs)
        self.assertEqual(sum(s["cores"] for s in slots_ir), 4)
        self.assertFalse(
            fleet.check_locked_launch_eligibility(
                h_idle_res, sp_second, {"cores": 8, "core_range": "32-39", "mem_gb": 10}, max_share=0.5
            )[0]
        )
        self.assertTrue(
            fleet.check_locked_launch_eligibility(
                h_idle_res, sp_second, {"cores": 4, "core_range": "36-39", "mem_gb": 10}, max_share=0.5
            )[0]
        )

        # (f) Detached-worker ack-timeout race regression (codex-2f29 PR#51 #2):
        # First attempt times out before acknowledging (`0.35s > 0.15s`), retry starts (`0.01s`) and acknowledges,
        # then slow first worker wakes up -> slow first worker MUST see revoked reservation and exit 3 without
        # clobbering `meta.json` or `accepted.json`!
        import threading
        import time
        with tempfile.TemporaryDirectory() as td_race:
            race_base = pathlib.Path(td_race)
            for sub in ("jobs", "certs", "telemetry", "verifier", "bin"):
                (race_base / sub).mkdir(parents=True, exist_ok=True)
            shutil.copy2(ROOT / "verifier" / "verify_cert.py", race_base / "verifier" / "verify_cert.py")
            fast_py_solver = race_base / "bin" / "fast_solver.py"
            fast_py_solver.write_text(
                'import time; time.sleep(0.05); '
                'print("MODE: COLLAPSE\\nStart (len 5): aaaaa\\n  Turn 1: rot=0, mult by (a)^-5 -> len 0\\n")\n',
                encoding="utf-8",
            )
            race_spec = {
                "id": "j_race",
                "mode": "collapse",
                "solver_argv_base": [sys.executable, str(fast_py_solver)],
                "verifier_argv": ["--target", "aaaaa"],
                "claim": {"mode": "collapse", "max_root_len": 0, "target": "aaaaa"},
            }
            req_race_slot = {"cores": 2, "core_range": "40-41", "mem_gb": 4}

            def _mock_probe_local(_host):
                jm = {}
                mp = race_base / "jobs" / "j_race.meta.json"
                if mp.exists():
                    m = json.loads(mp.read_text(encoding="utf-8"))
                    m["live"] = m.get("state") in ("RUNNING", "STARTING")
                    jm["j_race"] = m
                return {
                    "reachable": True, "bins_ready": True, "disk_avail_gb": 50.0,
                    "nproc": 48, "free_cores_est": 40, "mem_total_gb": 96.0, "mem_avail_gb": 80.0,
                    "ci_runner_active": False, "processes": [], "job_metas": jm,
                }

            slow_rc_holder = []
            fast_rc_holder = []
            workers = []

            def _spawn_delayed(delay_s, rid, holder):
                def _sp(_spec_rel):
                    def _bg():
                        time.sleep(delay_s)
                        rc_w = fleet.run_verified_job_lifecycle(
                            race_base, race_spec, rid, threads=2, unit_name=f"u-{rid}",
                            core_range="40-41", mem_gb=4, require_reservation=True,
                        )
                        holder.append(rc_w)
                    th = threading.Thread(target=_bg)
                    th.start()
                    workers.append(th)
                    return 0
                return _sp

            rc_first, _ = fleet.locked_reserve_and_spawn(
                race_base, race_spec, "run-slow-1", "u-1", req_race_slot,
                _spawn_delayed(0.35, "run-slow-1", slow_rc_holder),
                probe_fn=_mock_probe_local, stop_unit_fn=lambda _u: None,
                ack_timeout_s=0.15, poll_interval_s=0.02,
            )
            self.assertEqual(rc_first, 1)

            rc_second, _ = fleet.locked_reserve_and_spawn(
                race_base, race_spec, "run-fast-2", "u-2", req_race_slot,
                _spawn_delayed(0.01, "run-fast-2", fast_rc_holder),
                probe_fn=_mock_probe_local, stop_unit_fn=lambda _u: None,
                ack_timeout_s=1.0, poll_interval_s=0.02,
            )
            self.assertEqual(rc_second, 0)

            for th in workers:
                th.join(timeout=5.0)
            self.assertEqual(slow_rc_holder, [3])
            self.assertEqual(fast_rc_holder, [0])
            final_m = json.loads((race_base / "jobs" / "j_race.meta.json").read_text(encoding="utf-8"))
            final_acc = json.loads((race_base / "certs" / "j_race.accepted.json").read_text(encoding="utf-8"))
            self.assertEqual(final_m["run_id"], "run-fast-2")
            self.assertEqual(final_m["state"], "VERIFIED")
            self.assertEqual(final_acc["run_id"], "run-fast-2")

            # (g) Expired `STARTING` (> 60s), `stop` revoking fresh `STARTING`, and `STOPPED` preserved on solver exit
            #     (codex-8e3d PR#64 #3, codex-2f29 PR#66 #3, gemini-6135 PR#70 #3):
            exp_meta_p = race_base / "jobs" / "j_race.meta.json"
            exp_meta_p.write_text(json.dumps({
                "job": "j_race", "run_id": "run-expired", "state": "STARTING",
                "created_ts": time.time() - 65.0, "claim": race_spec["claim"],
            }), encoding="utf-8")
            self.assertFalse(fleet.is_starting_reservation_active(json.loads(exp_meta_p.read_text(encoding="utf-8"))))
            rc_exp = fleet.run_verified_job_lifecycle(
                race_base, race_spec, "run-expired", threads=1, require_reservation=True
            )
            self.assertEqual(rc_exp, 3)
            self.assertEqual(json.loads(exp_meta_p.read_text(encoding="utf-8"))["state"], "LAUNCH_EXPIRED_REVOKED")

            # Fresh `STARTING` revoked by `stop_host_jobs_local` -> worker exits 3!
            exp_meta_p.write_text(json.dumps({
                "job": "j_race", "run_id": "run-to-stop", "unit": "u-stop", "state": "STARTING",
                "created_ts": time.time(), "claim": race_spec["claim"],
            }), encoding="utf-8")
            stopped_units = []
            stop_msgs = fleet.stop_host_jobs_local(race_base, stop_unit_fn=lambda u: stopped_units.append(u))
            self.assertTrue(any("revoked pending STARTING" in m for m in stop_msgs))
            self.assertEqual(stopped_units, ["u-stop"])
            self.assertEqual(json.loads(exp_meta_p.read_text(encoding="utf-8"))["state"], "STOPPED")
            rc_after_stop = fleet.run_verified_job_lifecycle(
                race_base, race_spec, "run-to-stop", threads=1, require_reservation=True
            )
            self.assertEqual(rc_after_stop, 3)

            # `STOPPED` written while solver is running MUST NOT be overwritten with `FINISHED_NO_HIT`!
            nohit_py = race_base / "bin" / "nohit_solver.py"
            nohit_py.write_text("import sys; sys.exit(1)\n", encoding="utf-8")
            nohit_spec = dict(race_spec, solver_argv_base=[sys.executable, str(nohit_py)])

            def _simulate_concurrent_stop():
                cur = json.loads(exp_meta_p.read_text(encoding="utf-8"))
                cur["state"] = "STOPPED"
                exp_meta_p.write_text(json.dumps(cur), encoding="utf-8")

            rc_nh_stop = fleet.run_verified_job_lifecycle(
                race_base, nohit_spec, "run-stopped-midflight", threads=1, pre_exec_hook=_simulate_concurrent_stop
            )
            self.assertEqual(rc_nh_stop, 1)
            self.assertEqual(json.loads(exp_meta_p.read_text(encoding="utf-8"))["state"], "STOPPED")

            # (h) Continuous stage lock + `.stage_active.meta.json` cumulative CI reservation (PR#64 #2, PR#66 #2, PR#70 #2):
            import fcntl as _fcntl
            stg_test = race_base / ".staging.locktest"
            for sub in ("bin", "fleet", "verifier"):
                (stg_test / sub).mkdir(parents=True, exist_ok=True)
            shutil.copy2(ROOT / "fleet" / "fleet.py", stg_test / "fleet" / "fleet.py")
            shutil.copy2(ROOT / "verifier" / "verify_cert.py", stg_test / "verifier" / "verify_cert.py")
            for bname, bver in (("bbeam", fleet.ENGINE_SEARCH_VERSION), ("c5bfs", fleet.C5BFS_ENGINE_VERSION)):
                bp = stg_test / "bin" / bname
                bp.write_text(f"#!/usr/bin/env python3\nimport sys\nif '--version' in sys.argv: print({bver!r}); sys.exit(0)\n", encoding="utf-8")
                bp.chmod(0o755)

            lock_held_checked = []

            def _stage_runner_check(caps):
                # 1) Non-blocking LOCK_EX on `.host_launch.lock` from a separate process MUST fail while stage runs!
                r_nb = subprocess.run(
                    [sys.executable, "-c",
                     f"import fcntl, sys; f=open({str(race_base / 'jobs' / '.host_launch.lock')!r},'w'); "
                     "fcntl.flock(f.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)"],
                    capture_output=True, text=True,
                )
                self.assertNotEqual(r_nb.returncode, 0, "jobs/.host_launch.lock was NOT held during stage runner!")
                # 2) `.stage_active.meta.json` debits stage's 2 cores & 4G RAM against cumulative 8-core CI ceiling!
                sm = json.loads((race_base / "jobs" / ".stage_active.meta.json").read_text(encoding="utf-8"))
                sm["live"] = True
                h_mid_stage = {
                    "reachable": True, "bins_ready": True, "disk_avail_gb": 50.0,
                    "nproc": 48, "free_cores_est": 42, "mem_total_gb": 96.0, "mem_avail_gb": 76.0,
                    "ci_runner_active": True, "processes": [], "all_pinned_cores": [46, 47],
                    "job_metas": {"__stage__": sm},
                }
                ok_ms, _, cap_ms = fleet.compute_host_unsplit_capacity(h_mid_stage, max_share=0.5)
                self.assertTrue(ok_ms)
                self.assertEqual(cap_ms["budget_cores"], 6)  # 8 CI cap - 2 stage cores = 6 (never 8 -> 10!)
                lock_held_checked.append(caps["core_range"])
                return 0

            rc_stg = fleet.run_locked_stage_session(
                race_base, stg_test, "u-stg", "true",
                probe_fn=lambda _h: {
                    "reachable": True, "bins_ready": False, "disk_avail_gb": 50.0,
                    "nproc": 48, "free_cores_est": 42, "mem_total_gb": 96.0, "mem_avail_gb": 76.0,
                    "ci_runner_active": True, "processes": [], "job_metas": {},
                },
                runner_fn=_stage_runner_check,
            )
            self.assertEqual(rc_stg, 0)
            self.assertEqual(lock_held_checked, ["46-47"])
            self.assertFalse((race_base / "jobs" / ".stage_active.meta.json").exists())
            self.assertFalse(stg_test.exists())
            self.assertTrue(fleet.verify_staged_build_manifest(race_base))

        # 6) Strict `is_process_ours` & `verify_meta_ownership` refusal on foreign/reused PID & file readers!
        base = "/home/user/gemini-a631-burnside-compute"
        self.assertFalse(fleet.is_process_ours(base, "/tmp/other", "/tmp/other/bbeam", "./bbeam --word aA"))
        self.assertFalse(fleet.is_process_ours(base, "/home/user/other", "/bin/cat", f"cat {base}/README.md"))
        self.assertFalse(fleet.is_process_ours(base, "/home/user/other", "/usr/bin/less", f"less {base}/README.md"))
        self.assertFalse(fleet.is_process_ours(base, "/home/user/other", "/usr/bin/python3", f"python3 /tmp/x.py {base}/README.md"))
        self.assertTrue(fleet.is_process_ours(base, base, f"{base}/bin/bbeam", "./bin/bbeam --word aA"))
        self.assertTrue(fleet.is_process_ours(base, base, "/usr/bin/python3", "python3 fleet/fleet.py _run-job --base-dir x"))

        # Exact codex-8e3d & gemini-6135 reproduction: dead leader pid=100 + unrelated cat reader pid=101 in pgid=100
        b_rev = "/home/review/" + fleet.REMOTE_DIR
        m_rev = dict(state="VERIFIED", pid=100, pgid=100, start_ticks=9, base_dir=b_rev)
        ps_rev = {101: dict(pgid=100, start_ticks=10, cwd="/home/review/other",
                            exe="/bin/cat", cmd="cat " + b_rev + "/README.md")}
        self.assertEqual(fleet.verify_meta_ownership(m_rev, b_rev, ps_rev), ("REFUSED_OWNERSHIP_MISMATCH", 0))
        # Even if state were RUNNING, missing leader pid=100 MUST refuse!
        m_rev_run = dict(m_rev, state="RUNNING")
        self.assertEqual(fleet.verify_meta_ownership(m_rev_run, b_rev, ps_rev), ("REFUSED_OWNERSHIP_MISMATCH", 0))

        meta = {"job": "j1", "state": "RUNNING", "pid": 4242, "pgid": 4242, "start_ticks": 999111, "base_dir": base}
        # Stale reused PID belonging to another agent -> REFUSED_OWNERSHIP_MISMATCH
        foreign_table = {
            4242: {"pgid": 4242, "start_ticks": 888222, "cwd": "/home/user/other-agent", "exe": "/usr/bin/sleep", "cmd": "sleep 99"}
        }
        st_bad, pg_bad = fleet.verify_meta_ownership(meta, base, proc_table=foreign_table)
        self.assertEqual(st_bad, "REFUSED_OWNERSHIP_MISMATCH")
        self.assertEqual(pg_bad, 0)

        # Even same start_ticks with foreign member inside group -> REFUSED_OWNERSHIP_MISMATCH
        mixed_table = {
            4242: {"pgid": 4242, "start_ticks": 999111, "cwd": base, "exe": f"{base}/bin/bbeam", "cmd": "./bin/bbeam"},
            4243: {"pgid": 4242, "start_ticks": 999112, "cwd": "/tmp", "exe": "/tmp/bbeam", "cmd": "/tmp/bbeam"},
        }
        st_mix, _ = fleet.verify_meta_ownership(meta, base, proc_table=mixed_table)
        self.assertEqual(st_mix, "REFUSED_OWNERSHIP_MISMATCH")

        # Already exited PID -> ALREADY_EXITED
        st_dead, _ = fleet.verify_meta_ownership(meta, base, proc_table={})
        self.assertEqual(st_dead, "ALREADY_EXITED")

        # Leader with missing/foreign cwd MUST also refuse (codex-2127 PR#30 #1)
        bad_cwd_table = {
            4242: {"pgid": 4242, "start_ticks": 999111, "cwd": "/tmp", "exe": f"{base}/bin/bbeam", "cmd": f"{base}/bin/bbeam"}
        }
        self.assertEqual(
            fleet.verify_meta_ownership(meta, base, proc_table=bad_cwd_table),
            ("REFUSED_OWNERSHIP_MISMATCH", 0),
        )

        # Verified ours -> VERIFIED_OURS
        good_table = {
            4242: {"pgid": 4242, "start_ticks": 999111, "cwd": base, "exe": f"{base}/bin/bbeam", "cmd": "./bin/bbeam"}
        }
        st_ok, pg_ok = fleet.verify_meta_ownership(meta, base, proc_table=good_table)
        self.assertEqual(st_ok, "VERIFIED_OURS")
        self.assertEqual(pg_ok, 4242)

    def test_13_fleet_manifest_preflight_and_complete_queue_consumption(self):
        # Every single job in build_scheduled_job_specs() must pass R(2,5) HWW preflight & length-cap check!
        specs = fleet.build_scheduled_job_specs(hww=self.hww, campaign={})
        self.assertEqual(len(specs), 12)
        by_id = {s["id"]: s for s in specs}
        short = by_id["j2_mirror_theta_collapse"]
        long = by_id["j2_excursion_210"]
        self.assertEqual(short["claim"], long["claim"])
        self.assertEqual(short["verifier_argv"], long["verifier_argv"])
        self.assertNotIn("--excursion", short["solver_argv_base"])
        self.assertIn("--excursion", long["solver_argv_base"])
        self.assertEqual(long["search_sig"]["max_len"], 210)
        self.assertTrue(long["search_sig"]["excursion"])
        self.assertEqual(long["search_sig"]["zeta"], 0)

        # Confirm 82 = 84 split on fin_Q14Invisible_CommEplus and --max-root-len 5 on G_5 J_2 jobs
        q14_claim = by_id["fin_Q14Invisible_CommEplus"]["claim"]
        self.assertEqual((len(q14_claim["lhs"]), len(q14_claim["rhs"])), (82, 84))
        self.assertIn("--max-root-len", by_id["j2_bidir_Y1_plus5_light"]["verifier_argv"])

        # Simulate sequential fleet scheduling across 4 slots at a time: every job ID must be consumed ONCE!
        consumed = []
        done_metas = {}
        for _round in range(4):
            mock_state = {"hosts": [{"processes": [], "job_metas": dict(done_metas), "telemetry": []}]}
            batch = fleet.select_jobs_for_launch(specs, mock_state, max_count=4, rerun_finished=False)
            if not batch:
                break
            for sp in batch:
                self.assertNotIn(sp["id"], consumed)
                consumed.append(sp["id"])
                done_metas[sp["id"]] = {
                    "job": sp["id"],
                    "state": "FINISHED_NO_HIT",
                    "claim": sp["claim"],
                    "search_sig": sp["search_sig"],
                    "live": False,
                }
        self.assertEqual(consumed, [s["id"] for s in specs])

        # Regression (codex-2f29 #3, codex-8e3d #3, gemini-6135 #3):
        # Raw telemetry SOLVED with meta REJECTED_CERT MUST remain retryable (never retired by select_jobs_for_launch)!
        rej_state = {
            "hosts": [{
                "processes": [],
                "job_metas": {"j": {"job": "j", "state": "REJECTED_CERT", "live": False}},
                "telemetry": [{"job": "j", "status": "SOLVED"}],
                "verified_certs": [],
            }]
        }
        self.assertEqual(fleet.select_jobs_for_launch([{"id": "j"}], rej_state, 1), [{"id": "j"}])

        # Obsolete verified run for an old claim on the same job ID MUST NOT retire a revised manifest claim!
        old_claim = {"mode": "collapse", "max_root_len": 0, "target": "aaaaa"}
        new_claim = {"mode": "collapse", "max_root_len": 0, "target": "bbbbb"}
        obs_state = {
            "hosts": [{
                "host": "big",
                "processes": [],
                "job_metas": {"j": {"job": "j", "state": "VERIFIED", "run_id": "r1", "claim": old_claim, "live": False}},
                "telemetry": [],
                "verified_certs": [{"job": "j", "run_id": "r1", "claim": old_claim, "file": "j.accepted.json", "summary": "ACCEPTED [COLLAPSE]"}],
            }]
        }
        new_spec = {"id": "j", "claim": new_claim, "search_sig": {"claim": new_claim, "beam": 100}}
        self.assertFalse(fleet.evaluate_job_fleet_status(new_spec, obs_state)["verified"])
        self.assertEqual(fleet.select_jobs_for_launch([new_spec], obs_state, 1), [new_spec])
        self.assertNotEqual(
            dashboard.classify_job_display_state(None, None, obs_state["hosts"][0]["verified_certs"][0], expected_claim=new_claim),
            "VERIFIED",
        )

        # Regression (codex-8e3d PR#41 #3 & codex-2f29 PR#44 #1):
        # Old FINISHED_NO_HIT metadata missing `search_sig` (e.g. pre-tau_a W54 from 55d4779) MUST re-queue!
        raw_manifest = target_net.build_manifest(self.hww, tc_scan=False)
        w54_raw = [r for r in raw_manifest["split_finiteness_jobs"] if r["id"] == "fin_W54_mirror_tauA"][0]
        self.assertEqual(w54_raw["mirror_aut"], "AbaB")
        self.assertIn("tau_a", w54_raw["mirror_desc"])
        w54_sp = by_id["fin_W54_mirror_tauA"]
        argv = w54_sp["solver_argv_base"]
        self.assertEqual(argv[argv.index("--mirror-aut") + 1], "AbaB")
        self.assertEqual(w54_sp["search_sig"]["req_mirror_aut"], "AbaB")
        old_w54_state = {
            "hosts": [{
                "host": "big",
                "processes": [],
                "job_metas": {
                    w54_sp["id"]: {
                        "job": w54_sp["id"],
                        "state": "FINISHED_NO_HIT",
                        "claim": w54_sp["claim"],
                        "live": False,
                    }
                },
                "telemetry": [],
                "verified_certs": [],
            }]
        }
        self.assertEqual(fleet.select_jobs_for_launch([w54_sp], old_w54_state, 1), [w54_sp])

        # Regression (codex-8e3d PR#57 #3 & nonblocking scheduling fairness):
        # 1) Two hosts for fin_Eplus_split21: big has VERIFIED (run-1), mega has REJECTED_CERT (run-2, raw SOLVED).
        #    Terminal renderer MUST print VERIFIED only on big and UNVERIFIED on mega in BOTH host orders!
        ep_sp = by_id["fin_Eplus_split21"]
        h_big_v = {
            "host": "big", "display_name": "big", "size_spec": "48 vCPU", "reachable": True, "bins_ready": True,
            "hourly_usd": 1.68, "monthly_usd": 1128, "uptime_human": "1 h", "up_since": "now", "cost_so_far_usd": 1.68,
            "load1": 0.0, "nproc": 48, "free_cores_est": 48, "mem_total_gb": 96.0, "mem_avail_gb": 90.0,
            "processes": [],
            "job_metas": {ep_sp["id"]: {"job": ep_sp["id"], "run_id": "run-1", "state": "VERIFIED", "claim": ep_sp["claim"], "live": False}},
            "verified_certs": [{"job": ep_sp["id"], "run_id": "run-1", "claim": ep_sp["claim"], "file": "ep.accepted.json", "summary": "ACCEPTED [BIDIR_EQ]"}],
            "telemetry": [{"job": ep_sp["id"], "status": "SOLVED", "step": 5, "max_steps": 60, "start_len": 42, "min_len": 0, "cur_len": 0, "min_fox": 0, "visited": 100}],
        }
        h_mega_rej = {
            "host": "mega", "display_name": "mega", "size_spec": "32 vCPU", "reachable": True, "bins_ready": True,
            "hourly_usd": 2.00, "monthly_usd": 1344, "uptime_human": "1 h", "up_since": "now", "cost_so_far_usd": 2.00,
            "load1": 0.0, "nproc": 32, "free_cores_est": 32, "mem_total_gb": 256.0, "mem_avail_gb": 250.0,
            "processes": [],
            "job_metas": {ep_sp["id"]: {"job": ep_sp["id"], "run_id": "run-2", "state": "REJECTED_CERT", "claim": ep_sp["claim"], "live": False}},
            "verified_certs": [],
            "telemetry": [{"job": ep_sp["id"], "status": "SOLVED", "step": 23, "max_steps": 60, "start_len": 42, "min_len": 42, "cur_len": 42, "min_fox": 42, "visited": 900}],
        }
        for host_order in ([h_big_v, h_mega_rej], [h_mega_rej, h_big_v]):
            fl_two = {"timestamp": "now", "total_hourly_usd": 3.68, "total_monthly_usd": 2472, "total_cost_so_far_usd": 3.68, "hosts": host_order}
            ev_two = {ep_sp["id"]: fleet.evaluate_job_fleet_status(ep_sp, fl_two)}
            hj_two = {h["host"]: {ep_sp["id"]: fleet.evaluate_host_job_status(ep_sp, h)} for h in host_order}
            snap = dashboard.render_terminal_snapshot({
                "fleet": fl_two,
                "job_eval": ev_two,
                "host_job_eval": hj_two,
                "manifest_claims": {ep_sp["id"]: ep_sp["claim"]},
                "math": {
                    "sos": {"current_certified_rho": 16 / 3, "baseline_lambda_exact": "16/3", "target_threshold_twelve": 5.061238, "remaining_gap": 0.272095},
                    "tnet": {"s1_count": 1, "split_count": 8, "j2_count": 3},
                    "dag": {"num_pc_actor_memberships": 33},
                },
            })
            search_lines = [ln for ln in snap.splitlines() if f"[SEARCH {ep_sp['id']}" in ln]
            self.assertEqual(len(search_lines), 2)
            step5_ln = [ln for ln in search_lines if "step  5/60" in ln][0]
            step23_ln = [ln for ln in search_lines if "step 23/60" in ln][0]
            self.assertIn("VERIFIED", step5_ln)
            self.assertIn("UNVERIFIED", step23_ln)

        # 2) Current-signature FINISHED_NO_HIT on one host + REJECTED_CERT on another: consistent precedence
        #    (`finished_no_hit=True, failed_or_rejected=False`, 0 queued jobs)!
        h_big_nohit = dict(
            h_big_v,
            verified_certs=[],
            job_metas={ep_sp["id"]: {"job": ep_sp["id"], "run_id": "run-3", "state": "FINISHED_NO_HIT",
                                     "claim": ep_sp["claim"], "search_sig": ep_sp["search_sig"], "live": False}},
        )
        for host_order in ([h_big_nohit, h_mega_rej], [h_mega_rej, h_big_nohit]):
            fl_nh = {"hosts": host_order}
            ev_nh = fleet.evaluate_job_fleet_status(ep_sp, fl_nh)
            self.assertTrue(ev_nh["finished_no_hit"])
            self.assertFalse(ev_nh["failed_or_rejected"])
            self.assertEqual(fleet.select_jobs_for_launch([ep_sp], fl_nh, 1), [])

        # 3) Fair queue rotation: unattempted jobs take precedence over retryable failed jobs!
        s0, s1, s2, s3 = specs[0], specs[1], specs[2], specs[3]
        fair_state = {
            "hosts": [{
                "processes": [],
                "job_metas": {
                    s0["id"]: {"job": s0["id"], "state": "FAILED_SOLVER", "claim": s0["claim"], "live": False},
                    s1["id"]: {"job": s1["id"], "state": "REJECTED_CERT", "claim": s1["claim"], "live": False},
                },
                "verified_certs": [],
                "telemetry": [],
            }]
        }
        picked_2 = fleet.select_jobs_for_launch([s0, s1, s2, s3], fair_state, max_count=2)
        self.assertEqual([x["id"] for x in picked_2], [s2["id"], s3["id"]])
        picked_4 = fleet.select_jobs_for_launch([s0, s1, s2, s3], fair_state, max_count=4)
        self.assertEqual([x["id"] for x in picked_4], [s2["id"], s3["id"], s0["id"], s1["id"]])

    def test_14_atomic_cert_lifecycle_and_fail_closed_dashboard_gating(self):
        with tempfile.TemporaryDirectory() as td:
            base = pathlib.Path(td)
            (base / "verifier").mkdir()
            (base / "bin").mkdir()
            shutil.copy2(ROOT / "verifier" / "verify_cert.py", base / "verifier" / "verify_cert.py")
            fake_solver = base / "bin" / "fake_solver.py"

            def write_solver_script(body: str):
                fake_solver.write_text("#!/usr/bin/env python3\n" + body, encoding="utf-8")
                fake_solver.chmod(fake_solver.stat().st_mode | stat.S_IEXEC)

            spec = {
                "id": "unit_test_job",
                "mode": "collapse",
                "solver_argv_base": [sys.executable, str(fake_solver)],
                "verifier_argv": ["--target", "aaaaa"],
                "claim": {"mode": "collapse", "max_root_len": 0, "target": "aaaaa"},
            }
            acc_p = base / "certs" / "unit_test_job.accepted.json"
            meta_p = base / "jobs" / "unit_test_job.meta.json"

            # Case A: Failed solver (exit 2) -> NO accepted file created!
            write_solver_script("import sys\nsys.exit(2)\n")
            rc_a = fleet.run_verified_job_lifecycle(base, spec, "run-A", threads=1)
            self.assertNotEqual(rc_a, 0)
            self.assertFalse(acc_p.exists())

            # Case B: Solver exits 0 with INVALID certificate -> verifier rejects, NO accepted file created,
            # and dashboard classifier marks raw SOLVED telemetry as UNVERIFIED_HIT (never VERIFIED)!
            write_solver_script('print("MODE: COLLAPSE\\nStart (len 5): aaaaa\\n")\n')
            rc_b = fleet.run_verified_job_lifecycle(base, spec, "run-B", threads=1)
            self.assertNotEqual(rc_b, 0)
            self.assertFalse(acc_p.exists())
            self.assertEqual(
                dashboard.classify_job_display_state({"status": "SOLVED", "alive": False}, None, None),
                "UNVERIFIED_HIT",
            )

            # Case C: Valid proof -> accepted.json atomically published and validates against meta.json!
            write_solver_script(
                'print("MODE: COLLAPSE\\nStart (len 5): aaaaa\\n  Turn 1: rot=0, mult by (a)^-5 -> len 0\\n")\n'
            )
            rc_c = fleet.run_verified_job_lifecycle(base, spec, "run-C", threads=1)
            self.assertEqual(rc_c, 0)
            self.assertTrue(acc_p.exists())
            cert_c = json.loads(acc_p.read_text(encoding="utf-8"))
            meta_c = json.loads(meta_p.read_text(encoding="utf-8"))
            self.assertTrue(fleet.validate_accepted_cert_record(cert_c, meta_c, "unit_test_job"))
            self.assertEqual(
                dashboard.classify_job_display_state({"status": "SOLVED", "alive": False}, None, cert_c),
                "VERIFIED",
            )
            # Stale run_id or mismatched expected_claim MUST fail closed
            stale_cert = dict(cert_c, run_id="old-run-0")
            self.assertFalse(fleet.validate_accepted_cert_record(stale_cert, meta_c, "unit_test_job"))
            self.assertFalse(
                fleet.validate_accepted_cert_record(
                    cert_c, meta_c, "unit_test_job",
                    expected_claim={"mode": "collapse", "max_root_len": 0, "target": "b"},
                )
            )

            # Case D (codex-8e3d #75 §2): Failed rerun (either `locked_reserve_and_spawn(..., rerun_finished=True)`
            # spawn failure OR failed worker solver rerun) MUST preserve the prior validated proof (immutable
            # `certs/<jid>.<run_id>.proof.json`), keeping the job VERIFIED with queue size 0!
            proof_c_p = base / "certs" / "unit_test_job.run-C.proof.json"
            self.assertTrue(proof_c_p.is_file())

            write_solver_script("import sys\nsys.exit(1)\n")
            rc_d = fleet.run_verified_job_lifecycle(base, spec, "run-D", threads=1)
            self.assertNotEqual(rc_d, 0)
            self.assertTrue(acc_p.is_file())
            self.assertTrue(proof_c_p.is_file())
            self.assertEqual(json.loads(meta_p.read_text(encoding="utf-8"))["state"], "FINISHED_NO_HIT")
            proof_c = json.loads(proof_c_p.read_text(encoding="utf-8"))
            self.assertTrue(
                fleet.validate_proof_record(proof_c, "unit_test_job", expected_claim=spec["claim"], base_dir=base)
            )
            # Mismatched claim (`target="b"`) STILL fails closed against the preserved `target="aaaaa"` proof!
            self.assertFalse(
                fleet.validate_proof_record(
                    proof_c, "unit_test_job",
                    expected_claim={"mode": "collapse", "max_root_len": 0, "target": "b"},
                    base_dir=base,
                )
            )

            # Case E (codex-2f29 #3 reproduction): mismatched claim.target="b" vs verifier_argv=["--target","aaaaa"]
            # with a valid a^5 proof MUST fail closed (exit 2, FAILED_SOLVER, NO accepted.json)!
            write_solver_script(
                'print("MODE: COLLAPSE\\nStart (len 5): aaaaa\\n  Turn 1: rot=0, mult by (a)^-5 -> len 0\\n")\n'
            )
            spoof_acc_p = base / "certs" / "unit_test_spoof_job.accepted.json"
            spoof_meta_p = base / "jobs" / "unit_test_spoof_job.meta.json"
            spoof_spec = {
                "id": "unit_test_spoof_job",
                "mode": "collapse",
                "solver_argv_base": [sys.executable, str(fake_solver)],
                "verifier_argv": ["--target", "aaaaa"],
                "claim": {"mode": "collapse", "max_root_len": 0, "target": "b"},
            }
            rc_e = fleet.run_verified_job_lifecycle(base, spoof_spec, "run-E", threads=1)
            self.assertEqual(rc_e, 2)
            self.assertFalse(spoof_acc_p.exists())
            self.assertEqual(json.loads(spoof_meta_p.read_text(encoding="utf-8"))["state"], "FAILED_SOLVER")

            # And if verifier_argv is omitted on claim.target="b", claim-derived verifier_argv rejects a^5 proof!
            spoof_spec_no_va = {
                "id": "unit_test_spoof_job",
                "mode": "collapse",
                "solver_argv_base": [sys.executable, str(fake_solver)],
                "claim": {"mode": "collapse", "max_root_len": 0, "target": "b"},
            }
            rc_e2 = fleet.run_verified_job_lifecycle(base, spoof_spec_no_va, "run-E2", threads=1)
            self.assertEqual(rc_e2, 1)
            self.assertFalse(spoof_acc_p.exists())
            self.assertEqual(json.loads(spoof_meta_p.read_text(encoding="utf-8"))["state"], "REJECTED_CERT")

            # Case F (codex-2f29 PR#44 #1 upgrade / inherited-file reproduction):
            # Simulate an inherited pre-v2 (or tampered) accepted.json + meta.json + .cert on disk for fin_Eplus_split21
            # holding a COLLAPSE proof of `aaaaa` while claim is the 21=21 BIDIR_EQ equation.
            # `validate_accepted_cert_record(..., base_dir=base)` and `probe_fleet(["local"])` MUST reject it and re-queue!
            eplus_sp = [s for s in fleet.build_scheduled_job_specs(hww=self.hww) if s["id"] == "fin_Eplus_split21"][0]
            fake_home = base / "fake_home"
            rem_root = fake_home / fleet.REMOTE_DIR
            for sub in ("jobs", "certs", "verifier", "fleet", "bin"):
                (rem_root / sub).mkdir(parents=True, exist_ok=True)
            shutil.copy2(ROOT / "verifier" / "verify_cert.py", rem_root / "verifier" / "verify_cert.py")
            shutil.copy2(ROOT / "fleet" / "fleet.py", rem_root / "fleet" / "fleet.py")
            # Symlink finiteness so fleet.py import inside probe_host succeeds cleanly
            os.symlink(str(ROOT / "finiteness"), str(rem_root / "finiteness"))

            wrong_cert_p = rem_root / "certs" / "fin_Eplus_split21.old-run.cert"
            wrong_cert_p.write_text(
                "MODE: COLLAPSE\nStart (len 5): aaaaa\n  Turn 1: rot=0, mult by (a)^-5 -> len 0\n",
                encoding="utf-8",
            )
            import hashlib as _hl
            c_sha = _hl.sha256(wrong_cert_p.read_bytes()).hexdigest()
            v_sha = _hl.sha256((rem_root / "verifier" / "verify_cert.py").read_bytes()).hexdigest()

            for schema_val in (None, fleet.CERT_SCHEMA_VERSION):
                legacy_meta = {
                    "job": "fin_Eplus_split21",
                    "run_id": "old-run",
                    "state": "VERIFIED",
                    "claim": eplus_sp["claim"],
                    "cert_sha256": c_sha,
                    "verifier_sha256": v_sha,
                }
                legacy_acc = {
                    "job": "fin_Eplus_split21",
                    "run_id": "old-run",
                    "claim": eplus_sp["claim"],
                    "verifier_argv": eplus_sp["verifier_argv"],
                    "cert_sha256": c_sha,
                    "verifier_sha256": v_sha,
                    "accepted_line": "ACCEPTED [COLLAPSE]: target (len 5) is 1 in F_2/F_2^5 via 1 fifth-power steps (cyclic peak 5)",
                    "cert_file": wrong_cert_p.name,
                }
                if schema_val:
                    legacy_meta["cert_schema"] = schema_val
                    legacy_acc["cert_schema"] = schema_val
                (rem_root / "jobs" / "fin_Eplus_split21.meta.json").write_text(json.dumps(legacy_meta), encoding="utf-8")
                (rem_root / "certs" / "fin_Eplus_split21.accepted.json").write_text(json.dumps(legacy_acc), encoding="utf-8")

                self.assertFalse(
                    fleet.validate_accepted_cert_record(
                        legacy_acc, legacy_meta, "fin_Eplus_split21", eplus_sp["claim"], base_dir=rem_root
                    )
                )
                old_home = os.environ.get("HOME")
                try:
                    os.environ["HOME"] = str(fake_home)
                    st_loc = fleet.probe_fleet(["local"], manifest_claims={eplus_sp["id"]: eplus_sp["claim"]})
                finally:
                    if old_home is not None:
                        os.environ["HOME"] = old_home
                self.assertEqual(st_loc["hosts"][0]["verified_certs"], [])
                self.assertFalse(fleet.evaluate_job_fleet_status(eplus_sp, st_loc)["verified"])
                self.assertEqual(fleet.select_jobs_for_launch([eplus_sp], st_loc, 1), [eplus_sp])

            # Case G (codex-2f29 PR#51 #4 stale executable / interrupted staging reproduction):
            # 1) Old pre-v3 `bin/bbeam` (exiting 2 on `--version` and 1 on search) under current Python lifecycle
            #    MUST make `bins_ready=False`, MUST fail closed (`FAILED_SOLVER`, rc=2, NOT `FINISHED_NO_HIT / bbeam-v3`),
            #    and MUST keep J_2 retryable in `select_jobs_for_launch`!
            stale_bbeam = rem_root / "bin" / "bbeam"
            stale_c5bfs = rem_root / "bin" / "c5bfs"
            stale_bbeam.write_text(
                "#!/usr/bin/env python3\nimport sys\n"
                "sys.exit(2 if '--version' in sys.argv else 1)\n",
                encoding="utf-8",
            )
            stale_c5bfs.write_text(
                f"#!/usr/bin/env python3\nimport sys\n"
                f"if '--version' in sys.argv: print({fleet.C5BFS_ENGINE_VERSION!r}); sys.exit(0)\n"
                "sys.exit(0)\n",
                encoding="utf-8",
            )
            stale_bbeam.chmod(0o755)
            stale_c5bfs.chmod(0o755)
            self.assertFalse(fleet.verify_staged_build_manifest(rem_root))

            j2_sp = [s for s in fleet.build_scheduled_job_specs(hww=self.hww) if s["id"].startswith("j2_")][0]
            j2_quick = dict(
                j2_sp,
                solver_argv_base=["./bin/bbeam", "--mode", "collapse", "--beam", "25", "--steps", "1", "--maxlen", "84"],
            )
            rc_stale = fleet.run_verified_job_lifecycle(rem_root, j2_quick, "run-stale-bin", threads=2)
            self.assertEqual(rc_stale, 2)
            stale_j2_meta = json.loads((rem_root / "jobs" / f"{j2_quick['id']}.meta.json").read_text(encoding="utf-8"))
            self.assertEqual(stale_j2_meta["state"], "FAILED_SOLVER")

            old_home = os.environ.get("HOME")
            try:
                os.environ["HOME"] = str(fake_home)
                st_stale = fleet.probe_fleet(["local"], manifest_claims={j2_quick["id"]: j2_quick["claim"]})
            finally:
                if old_home is not None:
                    os.environ["HOME"] = old_home
            self.assertFalse(st_stale["hosts"][0]["bins_ready"])
            self.assertEqual(fleet.select_jobs_for_launch([j2_quick], st_stale, 1), [j2_quick])

            # 2) Isolated staging activation publishes verified `bin/build_manifest.json` last under `.host_launch.lock`!
            stg_dir = rem_root / ".staging.unit"
            for sub in ("bin", "fleet", "verifier", "jobs", "telemetry"):
                (stg_dir / sub).mkdir(parents=True, exist_ok=True)
            shutil.copy2(ROOT / "fleet" / "fleet.py", stg_dir / "fleet" / "fleet.py")
            shutil.copy2(ROOT / "verifier" / "verify_cert.py", stg_dir / "verifier" / "verify_cert.py")
            (stg_dir / "bin" / "bbeam").write_text(
                f"#!/usr/bin/env python3\nimport sys\n"
                f"if '--version' in sys.argv: print({fleet.ENGINE_SEARCH_VERSION!r}); sys.exit(0)\n"
                "sys.exit(1)\n",
                encoding="utf-8",
            )
            (stg_dir / "bin" / "c5bfs").write_text(
                f"#!/usr/bin/env python3\nimport sys\n"
                f"if '--version' in sys.argv: print({fleet.C5BFS_ENGINE_VERSION!r}); sys.exit(0)\n"
                "sys.exit(0)\n",
                encoding="utf-8",
            )
            (stg_dir / "bin" / "bbeam").chmod(0o755)
            (stg_dir / "bin" / "c5bfs").chmod(0o755)
            fleet.write_build_manifest(stg_dir)
            fleet.activate_staged_release_under_lock(rem_root, stg_dir)
            self.assertFalse(stg_dir.exists())
            self.assertTrue(fleet.verify_staged_build_manifest(rem_root))

            # Case H (codex-8e3d PR#64 #1/#4, codex-2f29 PR#66 #1/#4, gemini-6135 PR#70 #1/#4):
            # 1) Upgrade from legacy 54d0103 `fleet/fleet.py` lacking `verify_staged_build_manifest` MUST NOT crash
            #    `probe_host("local")` with AttributeError, AND caller/remote version skew MUST report `bins_ready=False`!
            (rem_root / "fleet" / "fleet.py").write_text("# legacy 54d0103 stub without verify_staged_build_manifest\nX = 1\n", encoding="utf-8")
            old_home = os.environ.get("HOME")
            try:
                os.environ["HOME"] = str(fake_home)
                h_upg = fleet.probe_host("local")
                # Simulate version skew in build_manifest.json (`bbeam-v3` vs current `bbeam-v4`)
                bm_p = rem_root / "bin" / "build_manifest.json"
                bm_cur = json.loads(bm_p.read_text(encoding="utf-8"))
                bm_p.write_text(json.dumps(dict(bm_cur, bbeam_version="bbeam-v3-skew")), encoding="utf-8")
                h_skew = fleet.probe_host("local")
                bm_p.write_text(json.dumps(bm_cur), encoding="utf-8")
            finally:
                if old_home is not None:
                    os.environ["HOME"] = old_home
            self.assertTrue(h_upg["reachable"], f"probe_host crashed on legacy fleet.py: {h_upg}")
            self.assertTrue(h_upg["bins_ready"])
            self.assertTrue(h_skew["reachable"])
            self.assertFalse(h_skew["bins_ready"])
            shutil.copy2(ROOT / "fleet" / "fleet.py", rem_root / "fleet" / "fleet.py")

            # 2) Release switch between Phase-1 locked verification and Phase-2 solver execution (`pre_exec_hook`):
            #    pinned per-run executable MUST run the pinned release (never the concurrently activated next binary)!
            marker_f = rem_root / "which_ran.txt"
            for rel_ver, tag in ((fleet.ENGINE_SEARCH_VERSION, "ran-current"), ):
                (rem_root / "bin" / "bbeam").write_text(
                    f"#!/usr/bin/env python3\nimport pathlib, sys\n"
                    f"if '--version' in sys.argv: print({rel_ver!r}); sys.exit(0)\n"
                    f"pathlib.Path({str(marker_f)!r}).write_text({tag!r}, encoding='utf-8')\n"
                    "sys.exit(1)\n",
                    encoding="utf-8",
                )
                (rem_root / "bin" / "bbeam").chmod(0o755)
            fleet.write_build_manifest(rem_root)

            def _switch_to_next_midflight():
                tmp_nxt = rem_root / "bin" / ".bbeam.next.tmp"
                tmp_nxt.write_text(
                    "#!/usr/bin/env python3\nimport pathlib, sys\n"
                    "if '--version' in sys.argv: print('bbeam-next'); sys.exit(0)\n"
                    f"pathlib.Path({str(marker_f)!r}).write_text('ran-next', encoding='utf-8')\n"
                    "sys.exit(1)\n",
                    encoding="utf-8",
                )
                tmp_nxt.chmod(0o755)
                os.replace(tmp_nxt, rem_root / "bin" / "bbeam")

            rc_pinned = fleet.run_verified_job_lifecycle(
                rem_root, j2_quick, "run-pinned-cur", threads=1, pre_exec_hook=_switch_to_next_midflight
            )
            self.assertEqual(rc_pinned, 1)
            self.assertEqual(marker_f.read_text(encoding="utf-8"), "ran-current")
            pinned_m = json.loads((rem_root / "jobs" / f"{j2_quick['id']}.meta.json").read_text(encoding="utf-8"))
            self.assertEqual(pinned_m["solver_binary_version"], fleet.ENGINE_SEARCH_VERSION)
            self.assertEqual(pinned_m["state"], "FINISHED_NO_HIT")

            # Case I (codex-8e3d #75 §2 & codex-2f29 #72 verifier upgrades over real `probe_fleet(["local"])`):
            # 1) Publish a genuine proof into `rem_root`, verify `probe_fleet(["local"])` sees VERIFIED and queue=0.
            # 2) Run `locked_reserve_and_spawn(..., rerun_finished=True)` with `spawn_fn` returning 2 (`LAUNCH_SPAWN_FAILED`):
            #    `probe_fleet(["local"])` MUST STILL see VERIFIED and queue=0!
            # 3) Simulate a `verify_cert.py` upgrade (new comment changing `verifier_sha256`):
            #    `probe_fleet(["local"])` replays intact `.cert` under upgraded `verify_cert.py` and STILL sees VERIFIED, queue=0!
            (rem_root / "bin" / "bbeam").write_text(
                f"#!/usr/bin/env python3\nimport sys\n"
                f"if '--version' in sys.argv: print({fleet.ENGINE_SEARCH_VERSION!r}); sys.exit(0)\n"
                'print("MODE: COLLAPSE\\nStart (len 5): aaaaa\\n  Turn 1: rot=0, mult by (a)^-5 -> len 0\\n")\n'
                "sys.exit(0)\n",
                encoding="utf-8",
            )
            (rem_root / "bin" / "bbeam").chmod(0o755)
            fleet.write_build_manifest(rem_root)
            a5_spec = {
                "id": "a5_proof_job",
                "mode": "collapse",
                "solver_argv_base": ["./bin/bbeam", "--mode", "collapse", "--word", "aaaaa"],
                "verifier_argv": ["--target", "aaaaa"],
                "claim": {"mode": "collapse", "max_root_len": 0, "target": "aaaaa"},
                "search_sig": {"engine_version": fleet.ENGINE_SEARCH_VERSION, "claim": {"mode": "collapse", "max_root_len": 0, "target": "aaaaa"}},
            }
            rc_a5 = fleet.run_verified_job_lifecycle(rem_root, a5_spec, "run-a5-1", threads=1)
            self.assertEqual(rc_a5, 0)

            old_home = os.environ.get("HOME")
            try:
                os.environ["HOME"] = str(fake_home)
                st_v1 = fleet.probe_fleet(["local"], manifest_claims={"a5_proof_job": a5_spec["claim"]})
                self.assertEqual(len(st_v1["hosts"][0]["verified_certs"]), 1)
                self.assertEqual(fleet.select_jobs_for_launch([a5_spec], st_v1, 1), [])

                # Failed retry via locked_reserve_and_spawn(..., rerun_finished=True) returning spawn rc=2:
                rc_sp_fail, msg_sp_fail = fleet.locked_reserve_and_spawn(
                    rem_root,
                    a5_spec,
                    "run-a5-retry-fail",
                    "unit-retry-fail",
                    {"cores": 2, "core_range": "14-15", "mem_gb": 3},
                    spawn_fn=lambda _rel: 2,
                    max_share=0.5,
                    rerun_finished=True,
                    probe_fn=lambda _h: {
                        "host": "local",
                        "reachable": True,
                        "nproc": 16,
                        "load1": 0.5,
                        "free_cores_est": 15,
                        "mem_total_kib": 32 * 1048576,
                        "mem_avail_kib": 24 * 1048576,
                        "disk_avail_kib": 50 * 1048576,
                        "ci_runner_active": False,
                        "staged": True,
                        "bins_ready": True,
                        "all_pinned_cores": [],
                        "total_cpu_pct": 0.0,
                        "processes": [],
                        "telemetry": [],
                        "job_metas": json.loads(json.dumps(st_v1["hosts"][0]["job_metas"])),
                        "verified_certs": json.loads(json.dumps(st_v1["hosts"][0]["verified_certs"])),
                    },
                )
                self.assertEqual(rc_sp_fail, 2, msg_sp_fail)
                retry_m = json.loads((rem_root / "jobs" / "a5_proof_job.meta.json").read_text(encoding="utf-8"))
                self.assertEqual(retry_m["state"], "LAUNCH_SPAWN_FAILED")

                st_v2 = fleet.probe_fleet(["local"], manifest_claims={"a5_proof_job": a5_spec["claim"]})
                self.assertEqual(len(st_v2["hosts"][0]["verified_certs"]), 1)
                self.assertEqual(fleet.select_jobs_for_launch([a5_spec], st_v2, 1), [])

                # Upgrade `verify_cert.py` (changing its SHA-256 while keeping replay identical):
                ver_rem = rem_root / "verifier" / "verify_cert.py"
                ver_rem.write_text(ver_rem.read_text(encoding="utf-8") + "\n# upgraded verifier comment\n", encoding="utf-8")
                st_v3 = fleet.probe_fleet(["local"], manifest_claims={"a5_proof_job": a5_spec["claim"]})
                self.assertEqual(len(st_v3["hosts"][0]["verified_certs"]), 1)
                self.assertEqual(fleet.select_jobs_for_launch([a5_spec], st_v3, 1), [])
            finally:
                if old_home is not None:
                    os.environ["HOME"] = old_home

    def test_15_round5_solver_cli_preflight_io_alias_and_orbit_regressions(self):
        # 1) Manifest & Python Central33 / raw-alphabet preflights (codex-2f29 #72 §1 & codex-8e3d #75 §1, §3.1, §3.5)
        specs = fleet.build_scheduled_job_specs(hww=self.hww)
        by_id = {s["id"]: s for s in specs}
        for jid_p6 in ("fin_Positive_U34_V29", "fin_Shlepkin_S1_30x30", "fin_OneShift_uz_eq_w"):
            self.assertEqual(by_id[jid_p6]["search_sig"]["max_trie_p"], 6)

        mf = target_net.build_manifest(self.hww, tc_scan=False)
        adj_row = [r for r in mf["split_finiteness_jobs"] if r["id"] == "fin_Adjacent76_46x46"][0]
        self.assertEqual(adj_row["route"], "Route4-Central33Grad-Gem807")

        # Forcing max_trie_p=5 on Positive34 MUST raise ValueError (Central33 span obstruction) before scheduling!
        bad_pos = dict([r for r in mf["split_finiteness_jobs"] if r["id"] == "fin_Positive_U34_V29"][0], max_trie_p=5)
        with self.assertRaises(ValueError) as ctx_span:
            fleet.build_scheduled_job_specs(manifest={"split_finiteness_jobs": [bad_pos], "j2_jobs": []}, hww=self.hww)
        self.assertIn("Central33 span obstruction", str(ctx_span.exception))

        # Forcing light_only=True on J_2 MUST raise ValueError (Central33 span obstruction)!
        bad_j2_light = {
            "id": "bad_j2_light",
            "mode": "collapse",
            "word": target_net.J2_WORD,
            "light_only": True,
            "max_len": 80,
        }
        with self.assertRaises(ValueError) as ctx_j2l:
            fleet.build_scheduled_job_specs(manifest={"split_finiteness_jobs": [], "j2_jobs": [bad_j2_light]}, hww=self.hww)
        self.assertIn("Central33 span obstruction", str(ctx_j2l.exception))

        # Malformed `"a!!"` MUST NOT self-cancel to `"a"` and MUST be rejected before reduction!
        self.assertEqual(target_net.free_red("a!!"), "a!!")
        self.assertEqual(gems.free_red("a!!"), "a!!")
        bad_bang = {"id": "bad_bang", "mode": "bidir-eq", "lhs": "a!!", "rhs": "a", "max_len": 20}
        with self.assertRaises(ValueError):
            fleet.build_scheduled_job_specs(manifest={"split_finiteness_jobs": [bad_bang], "j2_jobs": []}, hww=self.hww)

        # 2) CLI IO-alias & missing-input byte-preservation tests (codex-2f29 #72 §3)
        with tempfile.TemporaryDirectory() as td:
            td_p = pathlib.Path(td)
            open_p = td_p / "open80"
            orig_open = (target_net.J2_WORD + "\n").encode("utf-8")
            open_p.write_bytes(orig_open)
            r_tn_alias = subprocess.run(
                [sys.executable, "-B", str(ROOT / "finiteness" / "target_net.py"),
                 "--no-tc-scan", "--open-list", str(open_p), "--out", str(td_p / "." / "open80")],
                capture_output=True, text=True,
            )
            self.assertEqual(r_tn_alias.returncode, 2)
            self.assertEqual(open_p.read_bytes(), orig_open)

            r_tn_missing = subprocess.run(
                [sys.executable, "-B", str(ROOT / "finiteness" / "target_net.py"),
                 "--no-tc-scan", "--open-list", str(td_p / "nonexistent_open.txt")],
                capture_output=True, text=True,
            )
            self.assertEqual(r_tn_missing.returncode, 2)

            runs_p = td_p / "runs.jsonl"
            orig_runs = b'{"marker":"preserve-history"}\n'
            runs_p.write_bytes(orig_runs)
            for script_name in ("hww_dag.py", "sos_pincer.py"):
                r_al = subprocess.run(
                    [sys.executable, "-B", str(ROOT / "finiteness" / script_name),
                     "--telemetry", str(runs_p), "--out", str(td_p / "." / "runs.jsonl")],
                    capture_output=True, text=True,
                )
                self.assertEqual(r_al.returncode, 2)
                self.assertEqual(runs_p.read_bytes(), orig_runs)

            # 3) Union-Find orbit compression & {1,2}^2 parity-scale shortest spelling (codex-2f29 #72 bonus)
            triv_file = td_p / "triv4.txt"
            triv_file.write_text("aaaaa\n\nbbbbb\nababababab\n", encoding="utf-8")
            cl_fwd = target_net.build_manifest(self.hww, open80_path=str(triv_file), tc_scan=False)["aut_compressed_clusters"]
            self.assertEqual(len(cl_fwd), 1)
            self.assertEqual(cl_fwd[0]["status"], "SOLVED_BY_AUT_P")
            self.assertEqual(cl_fwd[0]["rep_word"], "")
            self.assertEqual(cl_fwd[0]["lines"], [1, 3, 4])

            open80_repo = ROOT.parent / "burnside-wordsearch" / "census" / "open80.txt"
            if open80_repo.is_file():
                raw80 = open80_repo.read_text(encoding="utf-8").splitlines()
                # Exact codex-2f29 #72 3-line J_2 witness (lines 1, 23, 26): forward and reversed both merge to 1 J2_ORBIT!
                j2_3_lines = [raw80[0], raw80[22], raw80[25]]
                for seq_name, seq_lines in (("j2_fwd.txt", j2_3_lines), ("j2_rev.txt", list(reversed(j2_3_lines)))):
                    p3 = td_p / seq_name
                    p3.write_text("\n".join(seq_lines) + "\n", encoding="utf-8")
                    cl3 = target_net.build_manifest(self.hww, open80_path=str(p3), tc_scan=False)["aut_compressed_clusters"]
                    self.assertEqual(len(cl3), 1)
                    self.assertEqual(cl3[0]["status"], "J2_ORBIT")
                    self.assertEqual(cl3[0]["lines"], [1, 2, 3])

                cl80 = target_net.build_manifest(self.hww, open80_path=str(open80_repo), tc_scan=False)["aut_compressed_clusters"]
                self.assertEqual(len(cl80), 62)
                c_l78 = [c for c in cl80 if 78 in c["lines"]][0]
                self.assertEqual(c_l78["compressed_syl"], 248)
                self.assertEqual(c_l78["compressed_f2_len"], 307)

            # 4) Compiled C++ `bbeam` end-to-end CLI regressions (codex-2f29 #72 §1,§4 & codex-8e3d #75 §3.2,§3.3,§3.4)
            bbeam_exe = self.bbeam_bin
            ver_py = ROOT / "verifier" / "verify_cert.py"

            # (a) Explicit empty `--word ""` -> 0-turn collapse (NOT J_2!)
            r_emp = subprocess.run(
                [str(bbeam_exe), "--threads", "1", "--class", "3", "--steps", "1", "--beam", "4",
                 "--mode", "collapse", "--word", ""],
                capture_output=True, text=True, check=True,
            )
            self.assertIn("Start (len 0): ", r_emp.stdout)
            subprocess.run(
                [sys.executable, "-O", str(ver_py), "--target", ""],
                input=r_emp.stdout, text=True, capture_output=True, check=True,
            )

            # (b) Explicit `--mode bidir-conj --word aaaaa --word-b ""` -> 1-turn collapse to "" (NOT Y_1^5!),
            #     and `--mode bidir-conj --word "" --word-b J_2` does NOT return a 0-turn J_2=J_2 false hit!
            r_bc_emp = subprocess.run(
                [str(bbeam_exe), "--threads", "1", "--class", "3", "--steps", "2", "--beam", "4",
                 "--mode", "bidir-conj", "--word", "aaaaa", "--word-b", ""],
                capture_output=True, text=True, check=True,
            )
            subprocess.run(
                [sys.executable, "-O", str(ver_py), "--target", "aaaaa", "--target-b", ""],
                input=r_bc_emp.stdout, text=True, capture_output=True, check=True,
            )
            r_bc_j2 = subprocess.run(
                [str(bbeam_exe), "--threads", "1", "--class", "3", "--steps", "1", "--beam", "2",
                 "--mode", "bidir-conj", "--word", "", "--word-b", target_net.J2_WORD],
                capture_output=True, text=True,
            )
            self.assertEqual(r_bc_j2.returncode, 1)

            # (c) Explicit `--mode bidir-eq --lhs "" --rhs ""` -> 0-turn verified proof
            r_eq_emp = subprocess.run(
                [str(bbeam_exe), "--threads", "1", "--class", "3", "--steps", "1", "--beam", "4",
                 "--mode", "bidir-eq", "--lhs", "", "--rhs", ""],
                capture_output=True, text=True, check=True,
            )
            subprocess.run(
                [sys.executable, "-O", str(ver_py), "--lhs", "", "--rhs", ""],
                input=r_eq_emp.stdout, text=True, capture_output=True, check=True,
            )

            # (d) `xyXY` word alias end-to-end solver -> verifier
            r_xy = subprocess.run(
                [str(bbeam_exe), "--threads", "1", "--class", "3", "--steps", "2", "--beam", "4",
                 "--word", "xxxxx"],
                capture_output=True, text=True, check=True,
            )
            subprocess.run(
                [sys.executable, "-O", str(ver_py), "--target", "xxxxx"],
                input=r_xy.stdout, text=True, capture_output=True, check=True,
            )

            # (e) `bbeam` Central33 span preflight rejects Positive34 at `--max-trie-p 5` with rc=2!
            r_obstr = subprocess.run(
                [str(bbeam_exe), "--threads", "1", "--class", "3", "--steps", "1", "--beam", "4",
                 "--mode", "bidir-eq", "--max-trie-p", "5",
                 "--lhs", target_net.U_POS34, "--rhs", target_net.V_POS29],
                capture_output=True, text=True,
            )
            self.assertEqual(r_obstr.returncode, 2)
            self.assertIn("Central33 span obstruction", r_obstr.stderr)

            # (f) Nonclosed walk Fox score: `abAbbbbb` vs `b` reports `len 1 (Fox=1)` and passes replay!
            r_fox_nc = subprocess.run(
                [str(bbeam_exe), "--mode", "bidir-conj", "--word", "abAbbbbb", "--word-b", "b",
                 "--light-only", "--class", "3", "--beam", "4", "--steps", "1", "--maxlen", "8", "--threads", "1"],
                capture_output=True, text=True, check=True,
            )
            self.assertIn("len 1 (Fox=1)", r_fox_nc.stdout)
            subprocess.run(
                [sys.executable, "-O", str(ver_py), "--target", "abAbbbbb", "--target-b", "b", "--max-root-len", "5"],
                input=r_fox_nc.stdout, text=True, capture_output=True, check=True,
            )

            # (g) Linear early exhaustion reports actual `step=1` (NOT `60`) and `"metric":"pair_gap"`!
            #     (Note: at --max-trie-p 3, Central33 span preflight already exits 2 on (abaB)^5; at --max-trie-p 4
            #      --maxlen 10, Central33 span passes and step 1 exhausts with 0 valid children <= 10!)
            tel_lin = td_p / "lin_exhaust.jsonl"
            r_lin_ex = subprocess.run(
                [str(bbeam_exe), "--mode", "bidir-eq", "--lhs", "abaBabaBab", "--rhs", "bABAbABAbA",
                 "--max-trie-p", "4", "--light-only", "--maxlen", "9", "--steps", "60",
                 "--beam", "4", "--threads", "1", "--class", "3", "--telemetry", str(tel_lin)],
                capture_output=True, text=True,
            )
            self.assertEqual(r_lin_ex.returncode, 1)
            tel_rows = [json.loads(ln) for ln in tel_lin.read_text(encoding="utf-8").splitlines() if ln.strip()]
            self.assertEqual(tel_rows[-1]["status"], "FINISHED_NO_HIT")
            self.assertEqual(tel_rows[-1]["step"], 1)
            self.assertEqual(tel_rows[-1]["visited"], 2)
            self.assertEqual(tel_rows[-1]["metric"], "pair_gap")

            # (h) Width one (`--beam 1`) gives 1 primary slot and solves `aaaaabbbbb` in 2 steps!
            r_beam1 = subprocess.run(
                [str(bbeam_exe), "--word", "aaaaabbbbb", "--light-only", "--no-mirror",
                 "--steps", "2", "--threads", "1", "--class", "3", "--maxlen", "30",
                 "--alpha", "100", "--beam", "1"],
                capture_output=True, text=True, check=True,
            )
            subprocess.run(
                [sys.executable, "-O", str(ver_py), "--target", "aaaaabbbbb", "--max-root-len", "5"],
                input=r_beam1.stdout, text=True, capture_output=True, check=True,
            )

    def test_16_round6_proof_store_locks_stop_stage_manifest_queue_dashboard_and_solver(self):
        from unittest.mock import patch

        def light_spec(x, jid="light"):
            w = x * 5
            out = f"MODE: COLLAPSE\nStart (len 5): {w}\n  Turn 1: rot=0, mult by ({x})^-5 -> len 0\n"
            return dict(
                id=jid,
                claim=dict(mode="collapse", target=w, max_root_len=5),
                solver_argv_base=[sys.executable, "-c", f"print({out!r})"],
            )

        def fresh_home(h):
            b = pathlib.Path(h) / fleet.REMOTE_DIR
            for d in ("fleet", "finiteness", "verifier"):
                shutil.copytree(ROOT / d, b / d, ignore=shutil.ignore_patterns("__pycache__"))
            return b

        def query(b, sp):
            fs = fleet.probe_fleet(["local"], manifest_claims={sp["id"]: sp["claim"]})
            return (
                len([c for c in fs["hosts"][0]["verified_certs"] if c["claim"] == sp["claim"]]),
                [s["id"] for s in fleet.select_jobs_for_launch([sp], fs, 1)],
            )

        run = fleet.run_verified_job_lifecycle
        # 1) codex-2f29 / codex-8e3d proof-preservation reproductions: interrupt, claim change, legacy upgrade.
        for case in ("interrupt", "change", "upgrade_solver", "upgrade_spawn", "stale_pointer"):
            with tempfile.TemporaryDirectory() as h, patch.dict(os.environ, {"HOME": h}):
                b = fresh_home(h)
                c = b / "certs"
                p = light_spec("a")
                self.assertEqual(run(b, p, "r1", 1), 0)
                if case == "interrupt":
                    real_replace = os.replace

                    def inject(src, dst):
                        if pathlib.Path(dst).name == "light.accepted.json":
                            raise OSError("interrupted publication")
                        return real_replace(src, dst)

                    with patch.object(fleet.os, "replace", inject):
                        with self.assertRaises(OSError):
                            run(b, p, "r2", 1)
                elif case == "change":
                    self.assertEqual(run(b, light_spec("b"), "r2", 1), 0)
                    self.assertEqual(query(b, light_spec("b")), (1, []))
                elif case in ("upgrade_solver", "upgrade_spawn"):
                    # Reproduce the d35b34f cert-v2 layout: accepted.json + jobs meta only.
                    (c / "light.r1.proof.json").unlink()
                    if case == "upgrade_solver":
                        failed = dict(p, solver_argv_base=[sys.executable, "-c", "raise SystemExit(2)"])
                        self.assertEqual(run(b, failed, "r2", 1), 2)
                    else:
                        hinfo = {
                            "host": "local", "reachable": True, "nproc": 16, "load1": 0.5, "free_cores_est": 15,
                            "mem_total_kib": 32 * 1048576, "mem_avail_kib": 24 * 1048576,
                            "disk_avail_kib": 50 * 1048576, "ci_runner_active": False, "staged": True,
                            "bins_ready": True, "all_pinned_cores": [], "total_cpu_pct": 0.0, "processes": [],
                            "telemetry": [], "job_metas": {}, "verified_certs": [],
                        }
                        rc_sp, _ = fleet.locked_reserve_and_spawn(
                            b, p, "r2", "unit-r2", {"cores": 2, "core_range": "14-15", "mem_gb": 3},
                            spawn_fn=lambda _rel: 1, rerun_finished=True, probe_fn=lambda _h: hinfo,
                        )
                        self.assertEqual(rc_sp, 1)
                    self.assertTrue((c / "light.r1.proof.json").is_file())
                else:
                    # A stale pointer copied from a different job must never cause deletion of that job's proof.
                    p2 = light_spec("b", jid="second")
                    self.assertEqual(run(b, p2, "r3", 1), 0)
                    shutil.copy2(c / "second.accepted.json", c / "light.accepted.json")
                    self.assertEqual(run(b, p, "r4", 1), 0)
                    self.assertTrue((c / "second.r3.cert").is_file())
                    self.assertEqual(query(b, p2), (1, []))
                self.assertTrue((c / "light.r1.cert").is_file(), case)
                n_ok, queue_ok = query(b, p)
                # Interrupt and stale-pointer cases legitimately keep BOTH valid proofs of the same claim discoverable.
                self.assertEqual(n_ok, 2 if case in ("interrupt", "stale_pointer") else 1, case)
                self.assertEqual(queue_ok, [], case)

        # 2) Launch lock deadline: a held stage lock makes launch return 4 without reserving or spawning.
        with tempfile.TemporaryDirectory() as td:
            b = pathlib.Path(td)
            (b / "jobs").mkdir()
            spawned = []
            with open(b / "jobs" / ".host_launch.lock", "w") as held:
                import fcntl as _fcntl
                _fcntl.flock(held.fileno(), _fcntl.LOCK_EX)
                fake_t = [0.0]

                def fake_clock():
                    return fake_t[0]

                def fake_sleep(dt):
                    fake_t[0] += 26.0  # simulate a long stage build holding the lock

                rc_l, msg_l = fleet.locked_reserve_and_spawn(
                    b, light_spec("a"), "rL", "unit-L", {"cores": 2, "core_range": "0-1", "mem_gb": 3},
                    spawn_fn=lambda rel: spawned.append(rel) or 0, lock_timeout_s=8.0,
                    clock_fn=fake_clock, sleep_fn=fake_sleep, probe_fn=lambda _h: {},
                )
                self.assertEqual(rc_l, 4, msg_l)
                self.assertEqual(spawned, [])
                self.assertFalse((b / "jobs" / "light.meta.json").exists())

                # 3) stop under a busy lock is INDETERMINATE and reported as failure
                (b / "jobs" / "x.meta.json").write_text(json.dumps({"job": "x", "state": "RUNNING"}), encoding="utf-8")
                msgs = fleet.stop_host_jobs_local(b, lock_timeout_s=0.1)
                self.assertTrue(msgs[0].startswith("INDETERMINATE"))
                self.assertTrue(fleet.stop_failed(msgs))
        self.assertTrue(fleet.stop_failed(["x: REFUSED_OWNERSHIP_MISMATCH (will NOT signal unverified PID/PGID)"]))
        self.assertFalse(fleet.stop_failed(["x: already exited", "y: skipped terminal state 'VERIFIED'"]))
        with tempfile.TemporaryDirectory() as home, patch.dict(os.environ, HOME=home):
            with patch.object(fleet, "run_ssh", lambda h, cmd, timeout=25: (255, "", "ssh: timeout")):
                self.assertFalse(fleet.stop_our_jobs(["big"]))
            with patch.object(fleet, "run_ssh", side_effect=[(0, "{}", ""), (0, "x: already exited\n", "")]):
                self.assertTrue(fleet.stop_our_jobs(["big"]))

        # 4) stage honors --max-share in both guards (8 free cores, 16 GiB: 0.1 must refuse, 0.5 must pass)
        h_stage = {
            "host": "ci8", "reachable": True, "nproc": 8, "load1": 0.0, "free_cores_est": 8,
            "mem_total_kib": 16 * 1048576, "mem_avail_kib": 16 * 1048576, "disk_avail_kib": 50 * 1048576,
            "ci_runner_active": False, "staged": False, "bins_ready": False, "all_pinned_cores": [],
            "total_cpu_pct": 0.0, "processes": [], "telemetry": [], "job_metas": {}, "verified_certs": [],
        }
        self.assertFalse(fleet.check_stage_host_guard(h_stage, max_share=0.1)[0])
        self.assertTrue(fleet.check_stage_host_guard(h_stage, max_share=0.5)[0])
        with patch.object(fleet, "probe_fleet", lambda hosts, manifest_claims=None: {"hosts": [h_stage]}):
            with self.assertRaises(RuntimeError) as ctx_st:
                fleet.stage_hosts(["ci8"], max_share=0.1)
            self.assertIn("Refusing to stage", str(ctx_st.exception))
        with tempfile.TemporaryDirectory() as td:
            stg = pathlib.Path(td) / ".staging.x"
            stg.mkdir()
            rc_stage = fleet.run_locked_stage_session(
                pathlib.Path(td), stg, "unit-stage", "true", max_share=0.1,
                probe_fn=lambda _h: h_stage, runner_fn=lambda caps: 0,
            )
            self.assertEqual(rc_stage, 3)

        # 5) Manifest: missing collapse word and an unsupported proof bound are rejected before scheduling
        with self.assertRaises(ValueError):
            fleet.build_scheduled_job_specs(
                manifest={"split_finiteness_jobs": [], "j2_jobs": [{"id": "missing", "mode": "collapse", "target": "a"}]},
                hww=self.hww,
            )
        with self.assertRaises(ValueError) as ctx_b:
            fleet.build_scheduled_job_specs(
                manifest={"split_finiteness_jobs": [{"id": "bound", "mode": "bidir-eq", "lhs": "AABAbb" * 5, "rhs": "",
                                                     "max_trie_p": 6, "max_root_len": 5, "max_len": 64}], "j2_jobs": []},
                hww=self.hww,
            )
        self.assertIn("max_root_len", str(ctx_b.exception))
        stock = fleet.build_scheduled_job_specs(hww=self.hww)
        self.assertEqual(len(stock), len({s["id"] for s in stock}))

        # 6) Queue fairness: expired / confirmed-dead attempts rotate behind untouched jobs
        s_exp, s_dead, s_new = stock[0], stock[1], stock[2]
        q_state = {"hosts": [{
            "processes": [], "verified_certs": [], "telemetry": [],
            "job_metas": {
                s_exp["id"]: {"job": s_exp["id"], "state": "LAUNCH_EXPIRED_REVOKED", "claim": s_exp["claim"], "live": False},
                s_dead["id"]: {"job": s_dead["id"], "state": "RUNNING", "claim": s_dead["claim"], "live": False},
            },
        }]}
        self.assertEqual([x["id"] for x in fleet.select_jobs_for_launch([s_exp, s_dead, s_new], q_state, 1)], [s_new["id"]])
        self.assertEqual(
            [x["id"] for x in fleet.select_jobs_for_launch([s_exp, s_dead, s_new], q_state, 3)],
            [s_new["id"], s_exp["id"], s_dead["id"]],
        )

        # 7) Terminal dashboard binds telemetry to the ACTIVE run: rejected retry is not shown as VERIFIED
        sp_a = light_spec("a")
        h_rej = {
            "host": "big", "reachable": True, "nproc": 16, "load1": 0.5, "free_cores_est": 15,
            "mem_total_gb": 32.0, "mem_avail_gb": 24.0, "disk_avail_gb": 50.0, "staged": True, "bins_ready": True,
            "ci_runner_active": False, "processes": [], "display_name": "big", "hourly_usd": 1.68,
            "verified_certs": [{"job": "light", "run_id": "r1", "claim": sp_a["claim"], "file": "light.r1.proof.json",
                                "summary": "ACCEPTED [COLLAPSE]", "proof_meta_bound": True}],
            "job_metas": {"light": {"job": "light", "run_id": "r2", "state": "REJECTED_CERT", "claim": sp_a["claim"], "live": False}},
            "telemetry": [{"job": "light", "mode": "collapse", "status": "SOLVED", "step": 29, "max_steps": 60,
                           "start_len": 5, "min_len": 0, "cur_len": 0, "visited": 9}],
        }
        fl_r = {"timestamp": "now", "total_hourly_usd": 1.68, "total_monthly_usd": 1128, "total_cost_so_far_usd": 1.0, "hosts": [h_rej]}
        snap_r = dashboard.render_terminal_snapshot({
            "fleet": fl_r,
            "job_eval": {"light": fleet.evaluate_job_fleet_status(sp_a, fl_r)},
            "host_job_eval": {"big": {"light": fleet.evaluate_host_job_status(sp_a, h_rej)}},
            "manifest_claims": {"light": sp_a["claim"]},
            "math": {
                "sos": {"current_certified_rho": 16 / 3, "baseline_lambda_exact": "16/3", "target_threshold_twelve": 5.061238, "remaining_gap": 0.272095},
                "tnet": {"s1_count": 1, "split_count": 8, "j2_count": 3},
                "dag": {"num_pc_actor_memberships": 33},
            },
        })
        ln_r = [ln for ln in snap_r.splitlines() if "[SEARCH light" in ln][0]
        self.assertIn("UNVERIFIED", ln_r)
        self.assertIn("prior verified proof kept", ln_r)
        self.assertIn("VERIFIED CERTIFICATE", snap_r)

        # 8) bbeam CLI: duplicate statement flags, one-side-dead gap metrics, cap edge case, meeting length
        bb = str(self.bbeam_bin)
        ver_py = ROOT / "verifier" / "verify_cert.py"
        r_dup = subprocess.run([bb, "--word", "a", "--word", "", "--threads", "1", "--class", "3"], capture_output=True, text=True)
        self.assertEqual(r_dup.returncode, 2)
        self.assertIn("duplicate CLI option", r_dup.stderr)
        with tempfile.TemporaryDirectory() as td:
            gap_p = pathlib.Path(td) / "gap.jsonl"
            subprocess.run([bb, "--mode", "bidir-eq", "--lhs", "", "--rhs", "a" * 10, "--class", "3", "--threads", "1",
                            "--beam", "4", "--steps", "1", "--telemetry", str(gap_p)], capture_output=True, text=True)
            last_g = json.loads(gap_p.read_text(encoding="utf-8").splitlines()[-1])
            self.assertEqual(last_g["min_len"], 5)
            self.assertEqual(last_g["min_fox"], 5)
            r_cap = subprocess.run([bb, "--mode", "bidir-eq", "--lhs", "bbbaaaaaBBB", "--rhs", "", "--maxlen", "1", "--light-only",
                                    "--steps", "1", "--threads", "1", "--beam", "4", "--class", "3"],
                                   capture_output=True, text=True, check=True)
            subprocess.run([sys.executable, "-O", str(ver_py), "--lhs", "bbbaaaaaBBB", "--rhs", ""],
                           input=r_cap.stdout, text=True, capture_output=True, check=True)
            meet_p = pathlib.Path(td) / "meet.jsonl"
            subprocess.run([bb, "--mode", "bidir-conj", "--word", "abAbbbbb", "--word-b", "b", "--light-only", "--class", "3",
                            "--beam", "4", "--steps", "1", "--maxlen", "8", "--threads", "1", "--telemetry", str(meet_p)],
                           capture_output=True, text=True, check=True)
            last_m = json.loads(meet_p.read_text(encoding="utf-8").splitlines()[-1])
            self.assertEqual((last_m["status"], last_m["meet_len"], last_m["cur_len"], last_m["min_fox"]), ("SOLVED", 1, 1, 1))

    def test_17_bbeam_trie_depth_and_telemetry(self):
        bb = [str(self.bbeam_bin), "--class", "3", "--threads", "1", "--beam", "4"]
        for invalid in ("2", "7", "3a"):
            r = subprocess.run(bb + ["--max-trie-p", invalid], capture_output=True, text=True)
            self.assertEqual(r.returncode, 2)
            self.assertIn("--max-trie-p", r.stderr)

        def telemetry(rc, *args):
            with tempfile.TemporaryDirectory() as td:
                path = pathlib.Path(td) / "rows.jsonl"
                r = subprocess.run(bb + ["--telemetry", str(path), *args], capture_output=True, text=True)
                self.assertEqual(r.returncode, rc, r.stderr)
                return [json.loads(s) for s in path.read_text(encoding="utf-8").splitlines()]

        rows = telemetry(1, "--word", target_net.J2_WORD, "--maxlen", "66", "--steps", "6",
                         "--excursion", "--zeta", "0")
        self.assertEqual([r["goal_len"] for r in rows], [54, 66, 49, 33, 16, 0, 0])
        peaks = [r["beam_peak"] for r in rows]
        self.assertEqual(peaks, sorted(peaks))
        self.assertTrue(all(r["cur_len"] <= r["beam_peak"] <= 66 for r in rows))
        self.assertGreater(peaks[-1], 42)
        for flags in (["--steps", "1"], ["--mode", "bidir-eq"]):
            bad = subprocess.run([*bb, "--excursion", *flags], capture_output=True, text=True)
            self.assertEqual(bad.returncode, 2)
            self.assertIn("--excursion", bad.stderr)

        # Both endpoints advance. The two seed-relative search scores are 30, the actual norm is 25.
        light = ["--light-only", "--max-trie-p", "3"]
        rows = telemetry(1, *light, "--mode", "bidir-eq", "--lhs", "a" * 15, "--rhs", "b" * 20, "--steps", "1")
        self.assertEqual([row["status"] for row in rows], ["RUNNING", "FINISHED_NO_HIT"])
        for row in rows:
            self.assertEqual((row["start_len"], row["cur_len"], row["min_fox"]), (35, 25, 25))

        # A peak-climbing frontier must not jump back to its historical minimum on the last row.
        rows = telemetry(1, "--word", target_net.J1_WORD, "--no-mirror", "--steps", "3", "--maxlen", "72")
        prev, last = rows[-2:]
        self.assertEqual((prev["status"], last["status"]), ("RUNNING", "FINISHED_NO_HIT"))
        self.assertGreater(prev["cur_len"], prev["min_len"])
        for key in ("step", "visited", "min_len", "cur_len", "min_fox"):
            self.assertEqual(last[key], prev[key], key)

        # Even immediate success must emit terminal telemetry. Equality measures a gap, conjugacy a word.
        for args, length, meet in (
            (["--word", "aA"], 0, 0),
            (["--mode", "bidir-eq", "--lhs", "ab", "--rhs", "ab"], 0, 2),
            (["--mode", "bidir-conj", "--word", "ab", "--word-b", "ba"], 2, 2),
        ):
            row, = telemetry(0, *light, *args)
            self.assertEqual((row["step"], row["status"], row["meet_len"]), (0, "SOLVED", meet))
            self.assertEqual((row["cur_len"], row["min_len"], row["min_fox"]), (length, length, length))

    def test_18_long_periods_and_linear_joins(self):
        bb = [str(self.bbeam_bin), "--class", "3", "--threads", "1", "--beam", "4"]
        verify = [sys.executable, "-O", str(ROOT / "verifier" / "verify_cert.py")]

        # A primitive length-19 period is beyond both the trie and short dynamic detector.
        w = "abaabAbbabaabABaBab" * 5
        args = ["--word", w, "--maxlen", str(len(w)), "--steps", "1", "--no-mirror"]
        light = subprocess.run([*bb, "--light-only", *args], capture_output=True, text=True)
        self.assertEqual(light.returncode, 2, light.stderr)
        self.assertIn("Central33 span obstruction", light.stderr)
        hit = subprocess.run([*bb, *args], capture_output=True, text=True, check=True)
        subprocess.run([*verify, "--target", w], input=hit.stdout, capture_output=True, text=True, check=True)

        # At exactly 2p+1 letters of contact the left frontier can grow
        # to the inverse of the remaining 56 letters in a single turn.
        left = w[:39]
        right = w[39:][::-1].swapcase()
        hit = subprocess.run([*bb, "--mode", "bidir-conj", "--word", left, "--word-b", right,
                              "--maxlen", "56", "--steps", "1"], capture_output=True, text=True, check=True)
        self.assertIn("-> len 56", hit.stdout)
        subprocess.run([*verify, "--target", left, "--target-b", right],
                       input=hit.stdout, capture_output=True, text=True, check=True)

        # The signed reversal sends cut 1 to 12 and ab to bA. The second fixture
        # consumes two explicit turns. The third needs a reflected special root.
        heavy = "AABabab" * 5
        swapped = heavy[::-1].translate(str.maketrans("abAB", "baBA"))
        # Fleet preflight must include exactly the signed reversals of
        # the special families available for this particular pair.
        raw = dict(id="reflected", mode="bidir-eq", lhs=heavy, rhs=swapped, max_len=36)
        manifest = {"split_finiteness_jobs": [raw], "j2_jobs": []}
        scheduled, = fleet.build_scheduled_job_specs(manifest, self.hww)
        self.assertEqual(scheduled["claim"]["rhs"], swapped)
        with self.assertRaisesRegex(ValueError, "excursion"):
            fleet.build_scheduled_job_specs(dict(manifest, split_finiteness_jobs=[dict(raw, excursion=True)]), self.hww)
        for lhs, rhs, cap, steps, flags, expected in (
            ("aabababababbA", "abbAbAbAbAbAA", 3, 1, ["--light-only"], "pos=12, insert (bA)^-5"),
            ("a" * 12 + "b", "aab", 13, 2, ["--light-only"], "LinearTurn 2: pos=0, insert (a)^-5"),
            (heavy, swapped, 35, 1, [], "pos=35, insert ("),
        ):
            pair = ["--lhs", lhs, "--rhs", rhs]
            result = subprocess.run(
                [*bb, "--mode", "bidir-eq", *flags, *pair, "--maxlen", str(cap), "--steps", str(steps)],
                capture_output=True, text=True, check=True,
            )
            self.assertIn(expected, result.stdout)
            with tempfile.TemporaryDirectory() as td:
                subprocess.run([*verify, *pair, "--emit-factors", str(pathlib.Path(td) / "factors.json")],
                               input=result.stdout, capture_output=True, text=True, check=True)

    def test_20_reflected_tail_pruning(self):
        # The right seed can delete each AABabab fifth, the left seed
        # needs the reflected move. The second layer must still see the
        # reflection of a previously reached right endpoint.
        rhs = "AABabab" * 5
        lhs = "ababABB" * 5
        for steps in (1, 2):
            pair = ["--lhs", lhs * steps, "--rhs", rhs * steps]
            cmd = [str(self.bbeam_bin), "--mode", "bidir-eq", "--class", "3", "--threads", "1",
                   "--beam", "4", "--maxlen", str(len(lhs) * steps), "--steps", str(steps),
                   "--tail-prune", *pair]
            hit = subprocess.run(cmd, capture_output=True, text=True)
            self.assertEqual(hit.returncode, 0, hit.stderr)
            subprocess.run([sys.executable, "-O", str(ROOT / "verifier" / "verify_cert.py"), *pair],
                           input=hit.stdout, capture_output=True, text=True, check=True)
            blocked = subprocess.run([*cmd, "--no-mirror"], capture_output=True, text=True)
            self.assertEqual(blocked.returncode, 2)
            self.assertIn("Central33 span obstruction", blocked.stderr)

        def schedule(**options):
            job = dict(id="tail", mode="bidir-eq", lhs=lhs, tail_prune=True, max_len=36, **options)
            spec, = fleet.build_scheduled_job_specs({"split_finiteness_jobs": [job], "j2_jobs": []}, self.hww)
            self.assertIn("--tail-prune", spec["solver_argv_base"])

        # A cyclic rotation preserves central coordinates but breaks the
        # linear reflection. Neither cache entry may leak into stock.
        rotated = rhs[1:] + rhs[:1]
        schedule(rhs=rhs)
        with self.assertRaisesRegex(ValueError, "Central33 span obstruction"):
            schedule(rhs=rotated)
        schedule(rhs=rotated, brick_profile="compact33")
        with self.assertRaisesRegex(ValueError, "Central33 span obstruction"):
            schedule(rhs=rotated)

    def test_19_explicit_mirror_preflight(self):
        # The unrestricted equality succeeds via baBA (test 18). An explicit
        # collapse mirror must never silently select that equality search.
        lhs, rhs = "AABabab" * 5, "ababABB" * 5
        eq = dict(mode="bidir-eq", lhs=lhs, rhs=rhs)
        conj = dict(mode="bidir-conj", word="ab", word_b="ab")
        for job, mirror in (
            (eq, "aBAb"), (eq, "nonsense"), (eq, "baBA"), (conj, "aBAb"),
            (dict(mode="collapse", word="bbbbb"), "AbaB"),
            (dict(mode="collapse", word=""), "nonsense"),
            (dict(mode="collapse", word=""), ""),
        ):
            raw = dict(job, id="bad_mirror", req_mirror_aut=mirror, max_len=36)
            with self.subTest(fleet=raw), self.assertRaisesRegex(ValueError, "req_mirror_aut"):
                fleet.build_scheduled_job_specs({"split_finiteness_jobs": [raw], "j2_jobs": []}, self.hww)
            args = [arg for key, value in job.items() for arg in ("--" + key.replace("_", "-"), value)]
            with self.subTest(cli=raw):
                result = subprocess.run(
                    [str(self.bbeam_bin), "--class", "3", "--threads", "1", "--beam", "4", "--steps", "1",
                     "--maxlen", "36", "--mirror-aut", mirror, *args], capture_output=True, text=True,
                )
                self.assertEqual(result.returncode, 2, result.stdout)
                self.assertIn("--mirror-aut", result.stderr)
                self.assertEqual(result.stdout, "")
        conflict = subprocess.run(
            [str(self.bbeam_bin), "--word", "", "--no-mirror", "--mirror-aut", "aBAb"],
            capture_output=True, text=True,
        )
        self.assertEqual(conflict.returncode, 2)
        self.assertIn("--no-mirror", conflict.stderr)


if __name__ == "__main__":
    unittest.main()
