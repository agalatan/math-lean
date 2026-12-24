"""Replay Route 1 cuts, fifth powers and rational Hankel witnesses (codex-8e3d)."""
from fractions import Fraction
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "finiteness"))

import sos_pincer as sos  # noqa: E402
import sos_cuts as cuts  # noqa: E402
import sos_walk as walk  # noqa: E402


def expectation(j, shift, f):
    """Multiply H * f * f directly before applying the six moments."""
    moments = (1, 5, 45, 485, 5725, 71525, 929805 + 5 * j)
    poly = [(35 + shift) ** 2, 6 * shift - 274, 9]
    for _ in range(2):
        product = [0] * (len(poly) + len(f) - 1)
        for i, a in enumerate(poly):
            for k, b in enumerate(f):
                product[i + k] += a * b
        poly = product
    return sum(a * b for a, b in zip(poly, moments))


class TestSOSReview(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory(prefix="burnside-sos-")
        cls.addClassCleanup(tmp.cleanup)
        cls.exe = Path(tmp.name) / "sos_sdp"
        subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-O2", "-Wall",
                        "-Wextra", "-Werror", "-pthread", str(ROOT / "engine/sos_sdp.cpp"),
                        "-o", str(cls.exe)], check=True)

    def test_external_proof_chain_connects_two_gram_classes(self):
        c, _ = sos.build_c_d_words()
        a, b, t = c*3, sos.inv_w(c)*2, c*8
        edges = [[a, t, [sos.inv_w(c)]], [t, b, [c, c]]]
        path = self.exe.with_suffix(".json")
        cmd = [self.exe, "--basis", "v1", "--no-auto-c5-d5", "--iters", "4", "--equalities", path]

        def run(rows):
            path.write_text(json.dumps(rows))
            return json.loads(subprocess.check_output(cmd))

        direct = run([[a, b, [c]]])
        self.assertEqual(direct["num_classes"], 48)
        for rows in ([], edges[:1], edges[1:], [["aaaaa", "", ["a"]]]):
            self.assertEqual(run(rows)["num_classes"], 49)
        for rows in (edges, edges[::-1]):
            chain = run(rows)
            self.assertEqual(chain["num_classes"], 48)
            self.assertEqual(chain["gram_int"], direct["gram_int"])
            cert = sos.certify_sos_sdp_json(chain)
            self.assertEqual(cert["verified_equalities"], 2)
            self.assertEqual(cert["rho_exact"], sos.certify_sos_sdp_json(direct)["rho_exact"])
        invalid = [edges[0], [t, b, [c]]]
        path.write_text(json.dumps(invalid))
        self.assertNotEqual(subprocess.run(cmd, capture_output=True).returncode, 0)
        with self.assertRaises(ValueError):
            sos.verify_exact_sos_certificate([], [], invalid)

    def test_exact_pivot_charge_and_malformed_basis(self):
        data = dict(basis=["", "a"], denom=1, oracle_r25_diagnostic=False,
                    gram_int=[[2, 1], [1, 1]])
        report = sos.certify_sos_sdp_json(data)
        self.assertEqual(report["diag_shift_exact"], "0")
        self.assertEqual(report["rho_exact"], "269")
        report = sos.certify_sos_sdp_json(dict(data, gram_int=[[1, 2], [2, 1]]))
        shift = Fraction(report["diag_shift_exact"])
        self.assertGreater(shift, 1)
        self.assertEqual(Fraction(report["rho_exact"]), 270 + 2*shift)
        for bad in ("aa", None, ["", 0]):
            with self.assertRaises(ValueError):
                sos.certify_sos_sdp_json(dict(data, basis=bad))

    def test_projection_repairs_only_cross_terms(self):
        data = dict(basis=["", "abAB"], denom=1, oracle_r25_diagnostic=False,
                    gram_int=[[1, 2], [2, 1]])
        self.assertNotEqual(sos.heisenberg_block("abAB"), (0, 0, 0))
        projected = sos.certify_sos_sdp_json(data, project_blocks=True)
        self.assertEqual(projected["diag_shift_exact"], "0")
        self.assertEqual(projected["rho_exact"], "266")
        self.assertFalse(projected["proves_finite"])
        for word in (*sos.build_c_d_words(), "aaaaa"):
            self.assertEqual(sos.heisenberg_block(word), (0, 0, 0))
            same = dict(data, basis=["", word])
            self.assertEqual(sos.certify_sos_sdp_json(same, project_blocks=True),
                             dict(sos.certify_sos_sdp_json(same), projected_blocks=True))
        for bad in (dict(oracle_r25_diagnostic=True), dict(equalities=[["a", "", []]]),
                    dict(gram_int=[[1, False], [0, 1]]), dict(basis=["", "ax"])):
            with self.assertRaises(ValueError):
                sos.certify_sos_sdp_json(dict(data, **bad), project_blocks=True)

    def test_geodesic_costs_are_conditional(self):
        report = walk.check()
        self.assertEqual(Fraction(report["L"]), Fraction("5.116284"))
        self.assertEqual(Fraction(report["W"]), Fraction("69.55"))
        a, b = walk.l_margins()
        self.assertGreater(a, 2996)
        self.assertGreater(b, 3)
        self.assertEqual(walk.shell_lower(30), 47560)
        self.assertEqual(walk.w_margins(), (Fraction(116231906951783, 28800000000),
                                            Fraction(5598520583783, 28800000000)))
        self.assertLess(min(walk.w_margins(Fraction("69.56"))), 0)
        with self.assertRaises(ArithmeticError):
            walk.path_bound([1, 10], Fraction("0.94"), walk.D7)
        for target in ("L", "W"):
            cert = sos.verify_exact_sos_certificate([], [], [], target=target)
            self.assertEqual(cert["conditional_geodesic_cost_exact"], report[target])
            self.assertFalse(cert["meets_conditional_geodesic_cost"])
            self.assertFalse(cert["proves_finite"])

    def test_exact_duals_and_census(self):
        self.assertEqual(cuts.census(), (681, 125, {6: 1152, 8: 544}))
        delta = {"": 8, **{c*k: -1 for c in "cdCD" for k in (1, 2)}}
        a = sos.qelem_add({"": 5}, delta, -1)
        x = sos.qelem_mul(a, a)
        for target, terms, expected in (
                ("L", [(3, sos.qelem_mul(delta, delta)), (-8, delta)], -Fraction(16, 3)),
                ("W", [(12, sos.qelem_mul(x, x)), (-217, x), (785, {"": 1})], -Fraction(9409, 48))):
            val = sum(k*n*cuts.price(w, target, 2) for k, poly in terms for w, n in poly.items())
            self.assertEqual(val, expected)
            self.assertEqual(cuts.price("", target, 2), 1)
            for w in ("cD", "dcCD", "ccdccc", "DCC"):
                self.assertEqual(cuts.price(w, target, 2), cuts.price(sos.inv_w(w), target, 2))
                self.assertEqual(cuts.price(w, target, 2), cuts.price(w+"ddddd", target, 2))

    def test_pilots_and_lean_targets(self):
        campaign = json.loads((ROOT / "fleet/campaign.json").read_text())
        rows = [r for r in campaign["extra_jobs"] if r["id"] in cuts.PAIRS]
        self.assertEqual([r["id"] for r in rows], list(cuts.PAIRS))
        hww = sos.HWWCollector()
        xy, = [j for j in campaign["extra_jobs"] if j["id"] == "fin_SOS_XY78"]
        self.assertEqual(cuts.audit_xy(xy, hww)["L_gap"], "3599024/6834375")
        with self.assertRaises(ValueError):
            cuts.audit_xy(dict(xy, lhs=xy["rhs"]), hww)
        relations = set()
        for i in range(1, 5):
            for j in range(1, 5):
                p, q = "a"*i, "b"*j
                syl = cuts.to_syl(sos.comm_w(p+q, q+p))
                for k, (g, _) in enumerate(syl):
                    if g == 0:
                        relations.add(tuple(syl[k:]+syl[:k]))
        self.assertEqual(len(relations), 48)
        for u, v in cuts.PAIRS.values():
            diff = u+sos.inv_w(v)
            syl = cuts.to_syl(diff.translate(cuts.CD))
            self.assertIn(tuple(syl), relations)
            self.assertEqual({len(k) for k in cuts.magnus3(diff)}, {3})
        reports = [cuts.audit(j, hww) for j in rows]
        self.assertEqual([r["index_bound_if_hit"] for r in reports], [625]*3)
        self.assertEqual([r["dual_gaps"] for r in reports], [
            {"L": "9581/10125", "W": "83111/144000"},
            {"L": "143/3375", "W": "83111/288000"},
            {"L": "9581/10125", "W": "83111/96000"}])
        with self.assertRaises(ValueError):
            cuts.audit(dict(rows[0], word=rows[1]["word"]), hww)
        # Exact bridges to ab52, ab58 from HeisenbergCriteria.lean.
        first, second = [j["word"] for j in rows[:2]]
        self.assertEqual(first[6:]+first[:6], "BabABAbaaBabABAbABabaaBAbABabaBAbAABabaBAbaBabAABAba")
        rotated = second[40:]+second[:40]
        root = "aBabABAb"
        self.assertEqual(rotated[:21], (root*5)[:21])
        reduced = cuts.cyc_red(sos.inv_w(root)*5 + rotated)
        self.assertEqual(reduced[11:]+reduced[:11],
                         "aBAbABabABAbaaBabABAbABabaBAbABabaBAbaBabAABAbaBabaBAbABab")

    def test_hankel_grid_witness(self):
        for j, shift in [(0, "5.088993"), (168, "5.061238")]:
            with self.subTest(j=j):
                result = sos.optimize_twelve_lower_pincer(j)
                self.assertEqual(Fraction(result["certified_shift_exact"]), Fraction(shift))
                value = expectation(j, Fraction(shift), result["witness_poly_c0_c1_c2"])
                self.assertEqual(value, Fraction(result["expectation_exact"]))
                self.assertLess(value, 0)
        # A small independent witness at the grid point lost to double rounding.
        self.assertEqual(expectation(0, Fraction("5.088993"), [356, -583, 97]),
                         Fraction(-3426911593099, 250000000000))

    def test_v2_cancellation_and_dual_scores(self):
        data = json.loads(subprocess.check_output([self.exe, "--basis", "v2", "--iters", "500"]))
        words = {sos.free_red(sos.inv_w(u) + v) for u in data["basis"] for v in data["basis"]}
        self.assertEqual(len(words), 881)
        self.assertEqual(data["num_classes"], 1 + 8 + 32 + 128 + 512)
        eqs = data["equalities"]
        replay = sos.verify_exact_sos_certificate([], [], eqs)
        self.assertEqual(replay["verified_equalities"], 200)
        c, d = sos.build_c_d_words()
        # c can cancel across the d boundary when these words are expanded in a,b.
        pair = {sos.free_red(c + d * 3 + c), sos.free_red(c + sos.inv_w(d) * 2 + c)}
        self.assertTrue(any({u, v} == pair for u, v, _ in eqs))
        with self.assertRaises(ValueError):
            sos.verify_exact_sos_certificate([], [], [[eqs[0][0], eqs[0][1], []]])

        # The baseline can win throughout, but the dual iteration still ranks cuts.
        self.assertAlmostEqual(data["float_rho"], 16 / 3, places=6)
        gaps = [cut["dual_gap"] for cut in data["top_dual_cuts"]]
        self.assertTrue(gaps)
        self.assertGreater(gaps[0], 0.1)
        self.assertEqual(gaps, sorted(gaps, reverse=True))


if __name__ == "__main__":
    unittest.main()
