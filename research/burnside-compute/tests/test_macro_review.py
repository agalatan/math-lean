"""Regression tests for HWW row counts and fifth-power export (codex-8e3d)."""
import pathlib
import subprocess
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "finiteness"))

import hww_dag as dag
import macro_laws as laws
from target_net import HWWCollector


class TestMacroReview(unittest.TestCase):
    def test_commuting_rows_are_counted_and_classified(self):
        hww = HWWCollector()
        counts = dag.collect_with_actor_tails(hww, (34, 34, 2, 1))
        self.assertEqual(counts["total_comm_steps"], 5)
        self.assertEqual(counts["defining_row_counts"], {"2,1": 1})
        self.assertEqual(counts["non_defining_row_counts"], {"34,1": 2, "34,2": 2})
        self.assertEqual(counts["pc_actor_row_counts"], {"34,1": 2, "34,2": 2})
        self.assertEqual(counts["distinct_non_defining_rows"], 2)

        counts = dag.collect_with_actor_tails(hww, (34, 3))
        self.assertEqual(counts["non_defining_row_counts"], {"34,3": 1})
        self.assertEqual(counts["pc_actor_row_counts"], {})

        reversal = (3, 4, 3, 3, 4, 4, -3, -4, -3, -3, -4, -4)
        counts = dag.collect_with_actor_tails(hww, reversal)
        total = sum(counts["defining_row_counts"].values()) + sum(counts["non_defining_row_counts"].values())
        self.assertEqual(total, counts["total_comm_steps"])

    def check_export(self, lhs, cert):
        result = subprocess.run(
            [sys.executable, "-BO", str(ROOT / "verifier" / "verify_cert.py"), "--lhs", lhs, "--rhs", ""],
            input=cert, capture_output=True, text=True,
        )
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("ACCEPTED [BIDIR_EQ]", result.stdout)

    def test_substitution_omits_only_identity_images(self):
        macro = next(m for m in laws.builtin_macro_laws() if m["name"] == "macro16_b1")
        for u, v, roots in [("a", "A", ["AA"]), ("", "", [])]:
            with self.subTest(u=u, v=v):
                inst = laws.instantiate_macro(macro, u, v)
                self.assertEqual(inst["inst_roots"], roots)
                self.assertEqual(inst["num_fifths"], len(roots))
                lhs = inst["inst_word"]
                self.check_export(lhs, laws.roots_to_bidir_eq_cert(lhs, "", inst["inst_roots"]))
        with self.assertRaises(ValueError):
            laws.roots_to_bidir_eq_cert("", "", [""])

    def test_dag_fifth_with_trivial_expansion(self):
        # g_3 = [b,a], so this nonempty DAG root reduces to the identity in F_2.
        root = (-2, -1, 2, 1, -3)
        words = {1: "a", 2: "b", 3: "BAba"}
        proof = dag.dag_macro_search(root * 5, (), words, macros=[], max_steps=1, max_dag_root_len=5)
        self.assertTrue(proof["found"])
        self.assertEqual(proof["num_flat_fifths"], 0)
        self.check_export("", proof["cert_text"])


if __name__ == "__main__":
    unittest.main()
