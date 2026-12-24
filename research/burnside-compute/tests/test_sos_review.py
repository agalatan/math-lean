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
        with tempfile.TemporaryDirectory(prefix="burnside-sos-") as tmp:
            exe = Path(tmp) / "sos_sdp"
            subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-O2", "-pthread",
                            str(ROOT / "engine/sos_sdp.cpp"), "-o", str(exe)], check=True)
            data = json.loads(subprocess.check_output([str(exe), "--basis", "v2", "--iters", "500"]))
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
