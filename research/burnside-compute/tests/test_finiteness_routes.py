#!/usr/bin/env python3
"""Unit & regression tests for Routes 1-4 B(2,5) finiteness algorithms (gemini-a631, task #835):
  - Route 1: C++17 ADMM/Jacobi SOS SDP solver (`engine/sos_sdp.cpp`) + exact Fraction LDL^T certifier
             and exact TWELVE.md 6-moment Hankel lower-pincer optimizer (`finiteness/sos_pincer.py`).
  - Route 2: S_1 / V subgroup finiteness target scanner & Central33 zero-cover synthesizer (`finiteness/target_net.py`).
  - Route 3: Universal 2-variable macro-law library (`finiteness/macro_laws.py`), exact HWW actor-tail collector,
             and compressed 34-generator DAG macro-prover (`finiteness/hww_dag.py`) + `verify_cert.py` replay.
  - Route 4: `bbeam-v11` (`--brick-profile compact33`, O(33) `bidir-eq` Central33 guidance, sound `--tail-prune`)
             and `fleet.py` scheduling/preflight support.
"""
import json
import os
import pathlib
import subprocess
import sys
import tempfile
import unittest

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "finiteness"))
sys.path.insert(0, str(ROOT / "fleet"))

import fleet  # noqa: E402
import hww_dag  # noqa: E402
import macro_laws  # noqa: E402
import sos_pincer  # noqa: E402
import target_net  # noqa: E402

VERIFIER = ROOT / "verifier" / "verify_cert.py"


class TestFinitenessRoutes1To4(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls._tmpdir = tempfile.TemporaryDirectory(prefix="burnside-routes-test-")
        cls.tmp = pathlib.Path(cls._tmpdir.name)
        cxx = os.environ.get("CXX", "c++")
        cls.sos_bin = cls.tmp / "sos_sdp"
        cls.bbeam_bin = cls.tmp / "bbeam"
        for src, dst in (
            (ROOT / "engine" / "sos_sdp.cpp", cls.sos_bin),
            (ROOT / "engine" / "bbeam.cpp", cls.bbeam_bin),
        ):
            r = subprocess.run(
                [cxx, "-O2", "-std=c++17", "-Wall", "-Wextra", "-Werror", "-pthread", str(src), "-o", str(dst)],
                capture_output=True,
                text=True,
            )
            if r.returncode != 0:
                raise RuntimeError(f"Failed compiling {src.name}:\n{r.stderr}")

    @classmethod
    def tearDownClass(cls):
        cls._tmpdir.cleanup()

    # ------------------------------------------------------------------
    # Route 1: SOS/SDP solver + exact Fraction certifier + TWELVE Hankel
    # ------------------------------------------------------------------
    def test_01_route1_sos_sdp_exact_certification_and_oracle_rejection(self):
        v_res = subprocess.run([str(self.sos_bin), "--version"], capture_output=True, text=True, check=True)
        self.assertEqual(v_res.stdout.strip(), "sos_sdp-v2")

        # (a) Unconditional v1 basis -> exact Fraction LDL^T certification
        v1_json = self.tmp / "sos_v1.json"
        r1 = subprocess.run(
            [str(self.sos_bin), "--basis", "v1", "--iters", "80", "--denom", "10000", "--out", str(v1_json)],
            capture_output=True,
            text=True,
        )
        self.assertEqual(r1.returncode, 0, r1.stderr)
        cert = sos_pincer.certify_sos_sdp_json(json.loads(v1_json.read_text(encoding="utf-8")))
        self.assertEqual(cert["target"], "L")
        self.assertEqual(cert["l1_err_exact"], "0")
        self.assertEqual(cert["verified_equalities"], 8)
        self.assertLess(cert["rho_float"], 5.34)
        self.assertFalse(cert["meets_twelve_cutoff"])
        self.assertFalse(cert["meets_cutoff"])
        self.assertFalse(cert["proves_finite"])

        # CLI --certify-sdp end-to-end check
        cli_cert = subprocess.run(
            [sys.executable, "-O", str(ROOT / "finiteness" / "sos_pincer.py"), "--certify-sdp", str(v1_json)],
            capture_output=True,
            text=True,
        )
        self.assertEqual(cli_cert.returncode, 0, cli_cert.stderr)
        self.assertIn("Exact Rational SOS Certificate", cli_cert.stdout)

        # (b) Diagnostic R(2,5) Heisenberg oracle on v2 drives float_rho < 1.0,
        #     and MUST be rejected fail-closed by the exact certifier!
        v2_oracle = self.tmp / "sos_v2_oracle.json"
        r2 = subprocess.run(
            [
                str(self.sos_bin), "--basis", "v2", "--oracle-r25-diagnostic",
                "--iters", "500", "--rho", "5.0", "--out", str(v2_oracle),
            ],
            capture_output=True,
            text=True,
        )
        self.assertEqual(r2.returncode, 0, r2.stderr)
        odata = json.loads(v2_oracle.read_text(encoding="utf-8"))
        self.assertTrue(odata["oracle_r25_diagnostic"])
        self.assertEqual(odata["num_classes"], 125)
        self.assertLess(odata["float_rho"], 1.0)
        with self.assertRaises(ValueError):
            sos_pincer.certify_sos_sdp_json(odata)

        # (c) CLI hygiene: duplicate flags, bad numbers, symlink --out (without --equalities),
        #     trailing garbage / mixed alphabet in --equalities, and --equalities/--out inode alias exit 2
        dup_r = subprocess.run(
            [str(self.sos_bin), "--basis", "v1", "--basis", "v1"],
            capture_output=True,
            text=True,
        )
        self.assertEqual(dup_r.returncode, 2)
        for bad_num in (["--iters", "-1"], ["--iters", "abc"], ["--denom", "5"], ["--rho", "nan"], ["--target", "Z"]):
            bn = subprocess.run([str(self.sos_bin), "--basis", "v1", *bad_num], capture_output=True, text=True)
            self.assertEqual(bn.returncode, 2, f"Expected exit 2 for {bad_num}")
        sym_out = self.tmp / "sos_symlink_out.json"
        sym_target = self.tmp / "sos_real_target.json"
        sym_target.write_text("{}", encoding="utf-8")
        sym_out.symlink_to(sym_target)
        sym_r = subprocess.run(
            [str(self.sos_bin), "--basis", "v1", "--iters", "10", "--out", str(sym_out)],
            capture_output=True,
            text=True,
        )
        self.assertEqual(sym_r.returncode, 2)
        eq_p = self.tmp / "eq_alias.json"
        eq_p.write_text("[]", encoding="utf-8")
        alias_r = subprocess.run(
            [str(self.sos_bin), "--basis", "v1", "--equalities", str(eq_p), "--out", str(eq_p)],
            capture_output=True,
            text=True,
        )
        self.assertEqual(alias_r.returncode, 2)
        for bad_eq_txt in ("[] garbage", '[["ax", "ax", []]]'):
            be = self.tmp / "bad_eq.json"
            be.write_text(bad_eq_txt, encoding="utf-8")
            ber = subprocess.run(
                [str(self.sos_bin), "--basis", "v1", "--equalities", str(be)],
                capture_output=True,
                text=True,
            )
            self.assertEqual(ber.returncode, 2)

        # Fail-closed type checks in sos_pincer.certify_sos_sdp_json
        v1_obj = json.loads(v1_json.read_text(encoding="utf-8"))
        missing_flag = dict(v1_obj)
        del missing_flag["oracle_r25_diagnostic"]
        with self.assertRaises(ValueError):
            sos_pincer.certify_sos_sdp_json(missing_flag)
        with self.assertRaises(ValueError):
            sos_pincer.certify_sos_sdp_json(dict(v1_obj, denom=True))

    def test_02_route1_twelve_lower_pincer_hankel_optimizer(self):
        # Six-moment lower bounds for J = 168 (TWELVE.md) and J = 0.
        r168 = sos_pincer.optimize_twelve_lower_pincer(168)
        self.assertTrue(r168["certified_expectation_negative"])
        self.assertGreater(r168["certified_shift_float"], 5.061237)
        self.assertLess(r168["certified_shift_float"], 5.061240)
        self.assertEqual(r168["J_bound"], 168)

        r0 = sos_pincer.optimize_twelve_lower_pincer(0)
        self.assertTrue(r0["certified_expectation_negative"])
        self.assertGreater(r0["certified_shift_float"], 5.08899)
        self.assertLess(r0["remaining_gap_to_16_3"], 0.24435)

        for bad_j in (-1, True):
            with self.assertRaises(ValueError):
                sos_pincer.optimize_twelve_lower_pincer(bad_j)
        neg_cli = subprocess.run(
            [sys.executable, "-O", str(ROOT / "finiteness" / "sos_pincer.py"), "--optimize-lower-J", "-1"],
            capture_output=True,
            text=True,
        )
        self.assertNotEqual(neg_cli.returncode, 0)

    def test_02b_route1_target_W_and_v3125_exact_obstructions(self):
        # Exact rational W baseline: W + 9409/48 = (1/48)*(24*X - 217)^*(24*X - 217), L1 = 0
        bw = sos_pincer.verify_baseline_W_exact()
        self.assertEqual(bw["baseline_lambda_exact"], "9409/48")
        self.assertEqual(bw["baseline_l1_error"], 0.0)
        self.assertEqual(bw["target_threshold_W_exact"], "251251/5345")

        # Exact Z[zeta_5] verification of both 5D unitary obstructions on V_3125 <= Q_14(G_5)
        obs = sos_pincer.verify_v3125_spectral_obstructions()
        self.assertEqual(obs["exact_ring"], "Z[zeta_5]")
        self.assertEqual(obs["rep1_L_cost_lower_bound"], "(7*sqrt(5)-5)/2")
        self.assertTrue(obs["rep1_exceeds_twelve_cutoff"])
        self.assertEqual(obs["rep2_X_eigenvalue"], 10)
        self.assertEqual(obs["rep2_W_eigenvalue"], -185)
        self.assertEqual(obs["rep2_W_cost_lower_bound_exact"], "185")
        self.assertTrue(obs["rep2_exceeds_W_cutoff"])

        cli_v3125 = subprocess.run(
            [sys.executable, "-O", str(ROOT / "finiteness" / "sos_pincer.py"), "--verify-v3125"],
            capture_output=True,
            text=True,
        )
        self.assertEqual(cli_v3125.returncode, 0, cli_v3125.stderr)
        self.assertIn("cost(L) >= (7*sqrt(5)-5)/2", cli_v3125.stdout)
        self.assertIn("X*u = 10*u => W*u = -185*u => cost(W) >= 185", cli_v3125.stdout)

        # sos_sdp-v2 --target W --basis v2 strict-PD Fraction LDL^T certification near the 9409/48 baseline
        w_json = self.tmp / "sos_w_v2.json"
        rw = subprocess.run(
            [str(self.sos_bin), "--target", "W", "--basis", "v2", "--iters", "10", "--denom", "4800", "--out", str(w_json)],
            capture_output=True,
            text=True,
        )
        self.assertEqual(rw.returncode, 0, rw.stderr)
        wdata = json.loads(w_json.read_text(encoding="utf-8"))
        self.assertEqual(wdata["target"], "W")
        self.assertAlmostEqual(wdata["float_rho"], 9409.0 / 48.0, places=4)
        wcert = sos_pincer.certify_sos_sdp_json(wdata)
        self.assertEqual(wcert["target"], "W")
        self.assertEqual(wcert["l1_err_exact"], "0")
        from fractions import Fraction
        self.assertEqual(
            Fraction(wcert["rho_exact"]),
            Fraction(9409, 48) + 41 * Fraction(wcert["diag_shift_exact"]),
        )
        self.assertAlmostEqual(wcert["rho_float"], 9409.0 / 48.0, places=4)
        self.assertFalse(wcert["meets_cutoff"])
        self.assertFalse(wcert["proves_finite"])

        # Diagnostic Heisenberg oracle on W drops strictly below 47.0 and is rejected fail-closed by certifier
        w_oracle = self.tmp / "sos_w_oracle.json"
        rwo = subprocess.run(
            [
                str(self.sos_bin), "--target", "W", "--basis", "v2", "--oracle-r25-diagnostic",
                "--iters", "400", "--rho", "0.2", "--out", str(w_oracle),
            ],
            capture_output=True,
            text=True,
        )
        self.assertEqual(rwo.returncode, 0, rwo.stderr)
        wodata = json.loads(w_oracle.read_text(encoding="utf-8"))
        self.assertTrue(wodata["oracle_r25_diagnostic"])
        self.assertEqual(wodata["num_classes"], 125)
        self.assertLess(wodata["float_rho"], 47.0)
        with self.assertRaises(ValueError):
            sos_pincer.certify_sos_sdp_json(wodata)
        with self.assertRaises(ValueError):
            sos_pincer.certify_sos_sdp_json({**wdata, "target": "BOGUS"})

        # Regression: combining --verify-v3125 with --certify-sdp (e.g. on an invalid oracle JSON),
        # --optimize-lower-J, or --telemetry MUST fail closed (never silently skip --certify-sdp!).
        for bad_cli in (
            ["--verify-v3125", "--certify-sdp", str(w_oracle)],
            ["--verify-v3125", "--optimize-lower-J", "0"],
            ["--certify-sdp", str(w_json), "--optimize-lower-J", "0"],
            ["--verify-v3125", "--telemetry", str(self.tmp / "tel.jsonl")],
        ):
            rc_bad = subprocess.run(
                [sys.executable, "-O", str(ROOT / "finiteness" / "sos_pincer.py"), *bad_cli],
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(rc_bad.returncode, 0, f"Expected non-zero exit for {bad_cli}")

    # ------------------------------------------------------------------
    # Route 2: S_1 / V target scanner & Central33 zero-cover synthesizer
    # ------------------------------------------------------------------
    def test_03_route2_s1_scanner_and_zero_cover_synthesizer(self):
        hww = target_net.HWWCollector()
        s1_hits = target_net.scan_s1_subgroup_targets(hww)
        by_name = {h["name"]: h for h in s1_hits}
        self.assertIn("Reversal_S1_g3_g4", by_name)
        self.assertIn("V_Heisenberg_comm_u", by_name)
        self.assertEqual(by_name["Reversal_S1_g3_g4"]["ab_len"], 42)
        self.assertEqual(by_name["Reversal_S1_g3_g4"]["central33_heavy_lee"], 0)
        self.assertEqual(by_name["V_Heisenberg_comm_u"]["tc_cosets"], 625)
        self.assertEqual(by_name["V_Heisenberg_comm_u"]["central33_heavy_lee"], 0)

        # Synthesize zero-heavy-cover residual for Positive34 (which originally has heavy_lee=16!)
        pos_diff = target_net.free_red(target_net.U_POS34 + target_net.inv_w(target_net.V_POS29))
        syn = target_net.synthesize_zero_cover_target(pos_diff, hww)
        self.assertEqual(syn["w_star_heavy_z"], "0000000000")
        self.assertGreater(syn["num_heavy_fifths_added"], 0)
        self.assertTrue(hww.is_trivial(syn["w_star"]))

        # Verify bbeam --light-only accepts the synthesized w_star (no Central33 obstruction; exit 0 or 1, never 2!)
        r_bb = subprocess.run(
            [
                str(self.bbeam_bin), "--mode", "collapse", "--light-only", "--class", "3",
                "--word", syn["w_star"], "--beam", "32", "--steps", "1", "--maxlen", str(len(syn["w_star"]) + 20),
                "--threads", "1",
            ],
            capture_output=True,
            text=True,
        )
        self.assertIn(r_bb.returncode, (0, 1), r_bb.stderr)

    # ------------------------------------------------------------------
    # Route 3: Macro laws, HWW actor-tail collector & DAG macro-prover
    # ------------------------------------------------------------------
    def test_04_route3_macro_laws_and_dag_prover(self):
        builtins = macro_laws.builtin_macro_laws()
        census = macro_laws.load_census_macro_laws()
        self.assertGreaterEqual(len(builtins), 5)
        self.assertGreaterEqual(len(census), 3)
        by_name = {m["name"]: m for m in builtins}
        self.assertIn("J1_pentagon_25", by_name)
        j1_m = by_name["J1_pentagon_25"]
        self.assertEqual(j1_m["law_len"], 42)
        self.assertEqual(j1_m["num_fifths"], 25)

        hww = target_net.HWWCollector()
        _, ab_words, _ = hww_dag.build_hww_generators_dag(hww)

        # Actor-tail collection on Reversal(g_3, g_4)
        rev_tails = hww_dag.collect_with_actor_tails(hww, (3, 4, 3, 3, 4, 4, -3, -4, -3, -3, -4, -4))
        self.assertTrue(rev_tails["is_trivial_in_r25"])
        self.assertGreater(rev_tails["total_comm_steps"], 0)
        self.assertGreater(rev_tails["distinct_non_defining_rows"], 0)

        # 2-step DAG macro proof: g_3^5 * J_1(g_3, g_4) == 1 -> unfolds to 26 flat F_2 fifth powers
        # and is independently accepted by verifier/verify_cert.py under python3 -O!
        j1_dag = hww_dag._gen_word_from_ab(j1_m["law_word"], (3,), (4,))
        lhs_dag = (3, 3, 3, 3, 3) + j1_dag
        res = hww_dag.dag_macro_search(
            lhs_dag, (), ab_words, macros=[j1_m], macro_pairs=[((3,), (4,))],
            beam_width=32, max_steps=3, max_dag_len=120,
        )
        self.assertTrue(res["found"])
        self.assertEqual(res["dag_steps"], 2)
        self.assertEqual(res["num_flat_fifths"], 26)

        cert_p = self.tmp / "dag_j1_g3g4.cert"
        cert_p.write_text(res["cert_text"], encoding="utf-8")
        lhs_ab = hww_dag.expand_gen_word(lhs_dag, ab_words)
        v_res = subprocess.run(
            [sys.executable, "-O", str(VERIFIER), "--lhs", lhs_ab, "--rhs", "", str(cert_p)],
            capture_output=True,
            text=True,
        )
        self.assertEqual(v_res.returncode, 0, v_res.stderr)
        self.assertTrue(v_res.stdout.strip().startswith("ACCEPTED [BIDIR_EQ]"))

        # Fail-closed Route 3 guards: bool generator index, empty root in cert, --emit-cert without --macro-demo
        with self.assertRaises(ValueError):
            hww_dag.free_red_gens((True,))
        with self.assertRaises(ValueError):
            macro_laws.roots_to_bidir_eq_cert("a", "a", [""])
        bad_dag_cli = subprocess.run(
            [sys.executable, "-O", str(ROOT / "finiteness" / "hww_dag.py"), "--emit-cert", str(self.tmp / "x.cert")],
            capture_output=True,
            text=True,
        )
        self.assertNotEqual(bad_dag_cli.returncode, 0)

    # ------------------------------------------------------------------
    # Route 4: bbeam-v11 compact33, bidir-eq Central33, sound --tail-prune
    # ------------------------------------------------------------------
    def test_05_route4_bbeam_v11_compact33_tail_prune_and_fleet(self):
        bv = subprocess.run([str(self.bbeam_bin), "--version"], capture_output=True, text=True, check=True)
        self.assertEqual(bv.stdout.strip(), "bbeam-v12")
        self.assertEqual(fleet.ENGINE_SEARCH_VERSION, "bbeam-v12")

        # Invalid flag combinations with --brick-profile compact33 and --tail-prune must exit 2
        for bad_args in (
            ["--brick-profile", "bogus", "--word", "aA"],
            ["--brick-profile", "compact33", "--light-only", "--word", "aA"],
            ["--brick-profile", "compact33", "--max-trie-p", "6", "--word", "aA"],
            ["--mode", "collapse", "--tail-prune", "--word", "aA"],
        ):
            rb = subprocess.run([str(self.bbeam_bin)] + bad_args, capture_output=True, text=True)
            self.assertEqual(rb.returncode, 2, f"Expected exit 2 for {bad_args}, got {rb.returncode}")

        # Stock max_trie_p=5 rejects Positive34 in bidir-eq (exit 2), while compact33 accepts & runs cleanly!
        r_stock = subprocess.run(
            [
                str(self.bbeam_bin), "--mode", "bidir-eq", "--class", "3",
                "--lhs", target_net.U_POS34, "--rhs", target_net.V_POS29,
                "--beam", "16", "--steps", "1", "--maxlen", "60", "--threads", "1",
            ],
            capture_output=True,
            text=True,
        )
        self.assertEqual(r_stock.returncode, 2)
        self.assertIn("Central33 span obstruction", r_stock.stderr)

        # With --brick-profile compact33 --tail-prune at --steps 1, Positive34 passes preflight (no exit 2)
        # and soundly finishes without collision (exit 1, since Positive34 needs >= 3 heavy turns > 2 turns!)
        r_c33_tp = subprocess.run(
            [
                str(self.bbeam_bin), "--mode", "bidir-eq", "--class", "3",
                "--brick-profile", "compact33", "--tail-prune",
                "--lhs", target_net.U_POS34, "--rhs", target_net.V_POS29,
                "--beam", "128", "--steps", "1", "--maxlen", "60", "--threads", "1",
            ],
            capture_output=True,
            text=True,
        )
        self.assertEqual(r_c33_tp.returncode, 1, r_c33_tp.stderr)

        # Soundness check: --tail-prune still solves a 2-step bidir-eq identity and verify_cert accepts it!
        lhs_2 = "aaaaabbbbb"
        rhs_2 = ""
        r_sol = subprocess.run(
            [
                str(self.bbeam_bin), "--mode", "bidir-eq", "--class", "3",
                "--brick-profile", "compact33", "--tail-prune",
                "--lhs", lhs_2, "--rhs", rhs_2,
                "--beam", "64", "--steps", "2", "--maxlen", "30", "--threads", "1",
            ],
            capture_output=True,
            text=True,
        )
        self.assertEqual(r_sol.returncode, 0, r_sol.stderr)
        cert_2 = self.tmp / "bidir_tp.cert"
        cert_2.write_text(r_sol.stdout, encoding="utf-8")
        v2 = subprocess.run(
            [sys.executable, "-O", str(VERIFIER), "--lhs", lhs_2, "--rhs", rhs_2, str(cert_2)],
            capture_output=True,
            text=True,
        )
        self.assertEqual(v2.returncode, 0, v2.stderr)

        # Fleet preflight accepts compact33 on Positive34 at max_trie_p=5 and rejects invalid combos
        hww = target_net.HWWCollector()
        good_manifest = {
            "split_finiteness_jobs": [{
                "id": "pos34_c33_test",
                "mode": "bidir-eq",
                "lhs": target_net.U_POS34,
                "rhs": target_net.V_POS29,
                "max_len": 84,
                "beam": 1000,
                "steps": 10,
                "max_trie_p": 5,
                "brick_profile": "compact33",
                "tail_prune": True,
            }],
            "j2_jobs": [],
        }
        specs = fleet.build_scheduled_job_specs(manifest=good_manifest, hww=hww)
        self.assertEqual(len(specs), 1)
        self.assertEqual(specs[0]["search_sig"]["brick_profile"], "compact33")
        self.assertTrue(specs[0]["search_sig"]["tail_prune"])
        self.assertIn("--brick-profile", specs[0]["solver_argv_base"])
        self.assertIn("--tail-prune", specs[0]["solver_argv_base"])

        for bad_job in (
            {
                "id": "pos34_bad_c33",
                "mode": "bidir-eq",
                "lhs": target_net.U_POS34,
                "rhs": target_net.V_POS29,
                "max_len": 84,
                "max_trie_p": 6,
                "brick_profile": "compact33",
            },
            {
                "id": "col_bad_tp",
                "mode": "collapse",
                "word": "aaaaa",
                "max_len": 30,
                "tail_prune": True,
            },
        ):
            with self.assertRaises(ValueError):
                fleet.build_scheduled_job_specs(
                    manifest={"split_finiteness_jobs": [bad_job], "j2_jobs": []}, hww=hww
                )

    # ------------------------------------------------------------------
    # Task #859: W52_mirror & W58_zero invariants and campaign job pack
    # ------------------------------------------------------------------
    def test_06_v_heisenberg_52_58_invariants_and_job_pack_preflight(self):
        import gems

        w52 = "BabABAbaaBabABAbABabaaBAbABabaBAbAABabaBAbaBabAABAba"
        w58 = "aBAbABabABAbaaBabABAbABabaBAbABabaBAbaBabAABAbaBabaBAbABab"
        self.assertEqual(len(w52), 52)
        self.assertEqual(len(w58), 58)
        self.assertEqual(target_net.cyc_red(w52), w52)
        self.assertEqual(target_net.cyc_red(w58), w58)

        hww = target_net.HWWCollector()
        self.assertTrue(hww.is_trivial(w52))
        self.assertTrue(hww.is_trivial(w58))

        bf37 = gems.BF37AffineG4()
        self.assertTrue(bf37.is_identity(w52))
        self.assertTrue(bf37.is_identity(w58))
        self.assertEqual(bf37.projected_double_area(w52), 0)
        self.assertEqual(bf37.projected_double_area(w58), 0)

        c33 = gems.Central33Collector(hww.rel)
        p52 = c33.profile(w52)
        p58 = c33.profile(w58)
        self.assertEqual((p52["light_lee"], p52["heavy_lee"]), (17, 0))
        self.assertEqual((p58["light_lee"], p58["heavy_lee"]), (0, 0))
        self.assertEqual(p58["z"], "0" * 33)

        mirrors52 = [name for name, _ in gems.detect_all_mirror_auts(w52)]
        self.assertIn("AbaB", mirrors52)

        pack_path = ROOT / "finiteness" / "v_heisenberg_jobs.json"
        pack = json.loads(pack_path.read_text(encoding="utf-8"))
        specs = fleet.build_scheduled_job_specs(manifest=pack, hww=hww)
        self.assertEqual(
            [sp["id"] for sp in specs],
            ["fin_V52_mirror_stock", "fin_V52_mirror_c33", "fin_V58_zero_stock", "fin_V58_zero_c33"],
        )
        expected_specs = {
            "fin_V52_mirror_stock": (w52, "stock", 6, "AbaB", 96),
            "fin_V52_mirror_c33": (w52, "compact33", 5, "AbaB", 96),
            "fin_V58_zero_stock": (w58, "stock", 6, "", 104),
            "fin_V58_zero_c33": (w58, "compact33", 5, "", 104),
        }
        for sp in specs:
            exp_word, exp_prof, exp_tp, exp_mir, exp_mlen = expected_specs[sp["id"]]
            self.assertEqual(sp["claim"], {"mode": "collapse", "max_root_len": 0, "target": exp_word})
            sig = sp["search_sig"]
            self.assertEqual(sig["brick_profile"], exp_prof)
            self.assertEqual(sig["max_trie_p"], exp_tp)
            self.assertEqual(sig["req_mirror_aut"], exp_mir)
            self.assertFalse(sig["light_only"])
            self.assertEqual((sig["max_len"], sig["beam"], sig["steps"]), (exp_mlen, 50000, 80))
            argv = sp["solver_argv_base"]
            self.assertIn(exp_word, argv)
            if exp_mir:
                self.assertIn("--mirror-aut", argv)
                self.assertIn(exp_mir, argv)
            else:
                self.assertNotIn("--mirror-aut", argv)

            # Smoke-test 1-step execution of bbeam from each generated solver_argv_base
            smoke_argv = [str(self.bbeam_bin)]
            i = 1
            while i < len(argv):
                if argv[i] == "--beam":
                    smoke_argv += ["--beam", "32"]
                    i += 2
                elif argv[i] == "--steps":
                    smoke_argv += ["--steps", "1"]
                    i += 2
                elif argv[i] == "--telemetry":
                    i += 2
                else:
                    smoke_argv.append(argv[i])
                    i += 1
            smoke_argv += ["--class", "3", "--threads", "1"]
            r = subprocess.run(smoke_argv, capture_output=True, text=True)
            self.assertIn(r.returncode, (0, 1), f"{sp['id']} failed: {r.stderr}")

    def test_07_g5_light_finiteness_partners(self):
        import gems
        hww = target_net.HWWCollector()
        c33 = gems.Central33Collector(hww.rel)

        pack_path = ROOT / "finiteness" / "g5_light_partners.json"
        pack = json.loads(pack_path.read_text(encoding="utf-8"))
        specs = fleet.build_scheduled_job_specs(manifest=pack, hww=hww)
        self.assertEqual(
            [sp["id"] for sp in specs],
            ["fin_W42_P60_light", "fin_V52_P78_light", "fin_V58_P82_light", "fin_Adj76_L9_light"],
        )

        # Verify each partner word_b is an explicit 1- or 2-factor product of fifth powers in F_2
        # and agrees with word on all 10 heavy Central33 coordinates (slots 23..32).
        explicit_factors = {
            "fin_W42_P60_light": ["AABBab", "baBBAA"],
            "fin_V52_P78_light": ["BAbabaB", "AbABBabbABAbaBa"],
            "fin_V58_P82_light": ["AAbbABB", "BABabbabbaBBaBBAbab"],
            "fin_Adj76_L9_light": ["AAbaBAbAB"],
        }

        for sp in specs:
            jid = sp["id"]
            claim = sp["claim"]
            self.assertEqual(claim["mode"], "bidir-conj")
            self.assertEqual(claim["max_root_len"], 5)
            wa, wb = claim["target"], claim["target_b"]

            rebuilt = ""
            for root in explicit_factors[jid]:
                rebuilt = target_net.free_red(rebuilt + root * 5)
            self.assertEqual(rebuilt, wb)
            self.assertTrue(hww.is_trivial(wa))
            self.assertTrue(hww.is_trivial(wb))

            pa = c33.profile(wa)
            pb = c33.profile(wb)
            self.assertEqual(pa["z"][23:], pb["z"][23:])

            sig = sp["search_sig"]
            self.assertTrue(sig["light_only"])
            self.assertEqual(sig["max_trie_p"], 5)
            self.assertIn("--max-root-len", sp["verifier_argv"])

            argv = sp["solver_argv_base"]
            smoke_argv = [str(self.bbeam_bin)]
            i = 1
            while i < len(argv):
                if argv[i] == "--beam":
                    smoke_argv += ["--beam", "32"]
                    i += 2
                elif argv[i] == "--steps":
                    smoke_argv += ["--steps", "1"]
                    i += 2
                elif argv[i] == "--telemetry":
                    i += 2
                else:
                    smoke_argv.append(argv[i])
                    i += 1
            smoke_argv += ["--class", "3", "--threads", "1"]
            r = subprocess.run(smoke_argv, capture_output=True, text=True)
            self.assertIn(r.returncode, (0, 1), f"{jid} failed: {r.stderr}")

    def test_08_short_finiteness_targets_invariants_lean_bindings_and_preflight(self):
        import gems

        hww = target_net.HWWCollector()
        c33 = gems.Central33Collector(hww.rel)
        bf37 = gems.BF37AffineG4()

        pack_path = ROOT / "finiteness" / "short_finiteness_targets.json"
        pack = json.loads(pack_path.read_text(encoding="utf-8"))
        specs = fleet.build_scheduled_job_specs(manifest=pack, hww=hww)
        expected_ids = [
            "fin_Bridge60_eq30_light",
            "fin_Bridge60_zero_light",
            "fin_Test54_eq26_28",
            "fin_Bridge50_eq25",
            "fin_Pos31_mirror_eq31",
            "fin_Triple125_L_eq44",
            "fin_Triple125_M_eq44",
        ]
        self.assertEqual([sp["id"] for sp in specs], expected_ids)

        # Cross-check exact literal spellings against Burnside5/Core/ShortCriteria.lean
        lean_path = ROOT.parent / "burnside-5" / "Burnside5" / "Core" / "ShortCriteria.lean"
        lean_text = lean_path.read_text(encoding="utf-8")
        expected_claims = {
            "fin_Bridge60_eq30_light": (
                "bidir-eq",
                5,
                "abABaBAbbaBABabAbaBABabbABaBAb",
                "baBABabbABaBAbabABaBAbbaBABabA",
                (0, 0),
                True,
            ),
            "fin_Bridge60_zero_light": (
                "collapse",
                5,
                "aBAbabABBabAbaBABabAbaBBAbabABabABaBAbbaBABabAbaBABabbABaBAb",
                "",
                (0, 0),
                True,
            ),
            "fin_Test54_eq26_28": (
                "bidir-eq",
                0,
                "aBaabaaBabABAAbAABAbaBaaba",
                "BabaaBabABAAbAABAbaBaabaaBab",
                (6, 0),
                False,
            ),
            "fin_Bridge50_eq25": (
                "bidir-eq",
                0,
                "aBAbabABBabAbaBAbaBBAbabA",
                "baBBAbabABabABBabAbaBBAbb",
                (29, 8),
                True,
            ),
            "fin_Pos31_mirror_eq31": (
                "bidir-eq",
                0,
                "aabbbababbbaabbbababbaaabbababb",
                "bbababbaaabbababbbaabbbababbbaa",
                (23, 16),
                False,
            ),
            "fin_Triple125_L_eq44": (
                "bidir-eq",
                0,
                "bAbaBAbbaBABaBAbbaBAbabABabABBabAbabABBabABa",
                "AbaBAbbaBABaBAbbaBAbabABabABBabAbabABBabABab",
                (22, 13),
                False,
            ),
            "fin_Triple125_M_eq44": (
                "bidir-eq",
                0,
                "bAbbaBAbabABabAbaBAbbabABBabABaBAbaBABabABBa",
                "AbbaBAbabABabAbaBAbbabABBabABaBAbaBABabABBab",
                (25, 8),
                False,
            ),
        }

        for sp in specs:
            jid = sp["id"]
            exp_mode, exp_mrl, exp_a, exp_b, exp_c33, exp_bf37 = expected_claims[jid]
            claim = sp["claim"]
            self.assertEqual(claim["mode"], exp_mode)
            self.assertEqual(claim["max_root_len"], exp_mrl)
            if exp_mode == "bidir-eq":
                self.assertEqual((claim["lhs"], claim["rhs"]), (exp_a, exp_b))
                self.assertIn(f'"{exp_a}"', lean_text)
                self.assertIn(f'"{exp_b}"', lean_text)
                rel_w = target_net.free_red(exp_a + target_net.inv_w(exp_b))
                if jid == "fin_Pos31_mirror_eq31":
                    self.assertEqual(exp_b, exp_a[::-1])
            else:
                self.assertEqual(claim["target"], exp_a)
                self.assertIn(f'"{exp_a}"', lean_text)
                rel_w = exp_a

            self.assertTrue(hww.is_trivial(rel_w))
            prof = c33.profile(rel_w)
            self.assertEqual((prof["light_lee"], prof["heavy_lee"]), exp_c33)
            self.assertEqual(bf37.is_identity(rel_w), exp_bf37)
            if exp_bf37:
                self.assertEqual(bf37.projected_double_area(rel_w), 0)

            argv = sp["solver_argv_base"]
            smoke_argv = [str(self.bbeam_bin)]
            i = 1
            while i < len(argv):
                if argv[i] == "--beam":
                    smoke_argv += ["--beam", "32"]
                    i += 2
                elif argv[i] == "--steps":
                    smoke_argv += ["--steps", "1"]
                    i += 2
                elif argv[i] == "--telemetry":
                    i += 2
                else:
                    smoke_argv.append(argv[i])
                    i += 1
            smoke_argv += ["--class", "3", "--threads", "1"]
            r = subprocess.run(smoke_argv, capture_output=True, text=True)
            self.assertIn(r.returncode, (0, 1), f"{jid} failed: {r.stderr}")

    def test_09_shear_cocycle_j1_discovery_replay_and_fail_closed(self):
        import shear_cocycle

        # (a) Blind end-to-end discovery & F_2 certificate compilation on J_1
        res_auto = shear_cocycle.solve_via_shear_cocycle(target_net.J1_WORD, max_cocycle_len=3)
        self.assertTrue(res_auto["found"])
        self.assertEqual(res_auto["target"], target_net.J1_WORD)
        self.assertGreater(res_auto["seeds_found"], 0)
        self.assertEqual(shear_cocycle.prod_fifths(res_auto["roots"]), target_net.J1_WORD)

        cert_auto = self.tmp / "j1_shear_auto.cert"
        cert_auto.write_text(res_auto["cert_text"], encoding="utf-8")
        v_auto = subprocess.run(
            [sys.executable, "-O", str(VERIFIER), "--lhs", target_net.J1_WORD, "--rhs", "", str(cert_auto)],
            capture_output=True,
            text=True,
        )
        self.assertEqual(v_auto.returncode, 0, v_auto.stderr)
        self.assertTrue(v_auto.stdout.strip().startswith("ACCEPTED [BIDIR_EQ]"))

        # (b) Explicit Burnside-Pentagon.tex §1 parameters (w = abAABaBB, k = 2, u = AABaaB, outer_conj = a)
        res_bp = shear_cocycle.compile_shear_cocycle_certificate(
            shear_name="a->aB",
            w="abAABaBB",
            k=2,
            u="AABaaB",
            outer_conj="a",
            expected_target=target_net.J1_WORD,
            shorten_roots=False,
        )
        self.assertEqual(res_bp["target"], target_net.J1_WORD)
        self.assertEqual(shear_cocycle.prod_fifths(res_bp["roots"]), target_net.J1_WORD)

        # (c) Target shear-orbit audit separates J_1/J_2 (80 seeds) from W42/Bridge50/Test54/Bridge60 (0 seeds)
        prof_rows = {r["name"]: r for r in shear_cocycle.scan_targets_shear_profile()}
        self.assertEqual(prof_rows["J1_control"]["exact_5piece_shear_seeds"], 80)
        self.assertEqual(prof_rows["J2_pentagon"]["exact_5piece_shear_seeds"], 80)
        self.assertEqual(prof_rows["W42_FortyTwo"]["exact_5piece_shear_seeds"], 0)
        self.assertEqual(prof_rows["Bridge60_zero"]["exact_5piece_shear_seeds"], 0)

        # (d) Fail-closed CLI and API validation
        with self.assertRaises(ValueError):
            shear_cocycle.compile_shear_cocycle_certificate("bogus", "ab", 1, "a")
        with self.assertRaises(ValueError):
            shear_cocycle.compile_shear_cocycle_certificate("a->aB", "ab", True, "a")
        with self.assertRaises(ValueError):
            shear_cocycle.apply_shear("a->aB", "abX", 1)

        sym_cert = self.tmp / "sym_shear.cert"
        real_cert = self.tmp / "real_shear.cert"
        real_cert.write_text("", encoding="utf-8")
        sym_cert.symlink_to(real_cert)
        for bad_cli in (
            [],
            ["--demo-j1", "--scan-short-targets"],
            ["--scan-short-targets", "--emit-cert", str(real_cert)],
            ["--demo-j1", "--emit-cert", str(sym_cert)],
            ["--solve", "invalidXYZ"],
        ):
            rc = subprocess.run(
                [sys.executable, "-O", str(ROOT / "finiteness" / "shear_cocycle.py"), *bad_cli],
                capture_output=True,
                text=True,
            )
            self.assertEqual(rc.returncode, 2, f"Expected exit 2 for {bad_cli}, got {rc.returncode}")


if __name__ == "__main__":
    unittest.main()
