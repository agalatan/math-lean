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
       + sequential queue consumption across all 11 jobs without duplicates or starving tail J_2 jobs.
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
        self.assertEqual(prof_pos["scalar_Q6"], 4)
        self.assertEqual(prof_pos["q4syl_pair"], [3, 3])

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
        self.assertEqual(len(rep["verified_macro_instantiations_on_g3_g4"]), 2)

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

        # Reject mixed alphabet in bbeam CLI cleanly (exit 2)
        r_bad = subprocess.run(
            [str(self.bbeam_bin), "--class", "3", "--word", "abxY", "--threads", "1"],
            capture_output=True, text=True,
        )
        self.assertEqual(r_bad.returncode, 2)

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

        # 4) --max-share > 0.5 -> MUST RAISE ValueError!
        with self.assertRaises(ValueError):
            fleet.compute_host_slot_budget(h_low_disk, max_share=0.55)

        # 5) CI runner online on 48-core big -> total cores <= 8, pinned strictly in upper half [24..47]!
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

        # 6) Strict `is_process_ours` & `verify_meta_ownership` refusal on foreign/reused PID!
        base = "/home/user/gemini-a631-burnside-compute"
        self.assertFalse(fleet.is_process_ours(base, "/tmp/other", "/tmp/other/bbeam", "./bbeam --word aA"))
        self.assertTrue(fleet.is_process_ours(base, base, f"{base}/bin/bbeam", "./bin/bbeam --word aA"))

        meta = {"job": "j1", "pid": 4242, "pgid": 4242, "start_ticks": 999111, "base_dir": base}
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

        # Verified ours -> VERIFIED_OURS
        good_table = {
            4242: {"pgid": 4242, "start_ticks": 999111, "cwd": base, "exe": f"{base}/bin/bbeam", "cmd": "./bin/bbeam"}
        }
        st_ok, pg_ok = fleet.verify_meta_ownership(meta, base, proc_table=good_table)
        self.assertEqual(st_ok, "VERIFIED_OURS")
        self.assertEqual(pg_ok, 4242)

    def test_13_fleet_manifest_preflight_and_complete_queue_consumption(self):
        # Every single job in build_scheduled_job_specs() must pass R(2,5) HWW preflight & length-cap check!
        specs = fleet.build_scheduled_job_specs(hww=self.hww)
        self.assertEqual(len(specs), 11)
        by_id = {s["id"]: s for s in specs}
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
                done_metas[sp["id"]] = {"job": sp["id"], "state": "FINISHED_NO_HIT", "live": False}
        self.assertEqual(consumed, [s["id"] for s in specs])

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
            # Stale run_id mismatch MUST fail closed
            stale_cert = dict(cert_c, run_id="old-run-0")
            self.assertFalse(fleet.validate_accepted_cert_record(stale_cert, meta_c, "unit_test_job"))

            # Case D: Rerun following success where solver FAILS -> prior accepted.json is PURGED!
            write_solver_script("import sys\nsys.exit(1)\n")
            rc_d = fleet.run_verified_job_lifecycle(base, spec, "run-D", threads=1)
            self.assertNotEqual(rc_d, 0)
            self.assertFalse(acc_p.exists())


if __name__ == "__main__":
    unittest.main()
