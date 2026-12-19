#!/usr/bin/env python3
"""Tests of scripts/check_used.py: the parts that need no Lean (the roots, the generated script, the report)."""
import pathlib
import sys
import tempfile
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import check_used  # noqa: E402


class Used(unittest.TestCase):
    def project(self, tmp):
        root = pathlib.Path(tmp)
        (root / "odd-order" / "OddOrder").mkdir(parents=True)
        (root / "odd-order" / "lakefile.toml").write_text('name = "odd-order"\n[[lean_lib]]\nname = "OddOrder"\n')
        (root / "odd-order" / "Axioms.lean").write_text(
            "import OddOrder\n#print axioms OddOrder.main\n-- #print axioms OddOrder.no\n#print axioms OddOrder.agree\n")
        (root / "odd-order" / "OddOrder" / "Lemmas.lean").write_text(
            "namespace OddOrder\nprivate theorem aux : True := trivial\ndef agree : Prop := True\n"
            "instance : Inhabited Nat := ⟨0⟩\nend OddOrder\n")
        return root

    def test_roots_and_script(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = self.project(tmp)
            self.assertEqual(check_used.roots("odd-order", root), ["OddOrder.agree", "OddOrder.main"])
        text = check_used.lean_source("OddOrder", ["OddOrder.agree", "OddOrder.main"])
        self.assertTrue(text.startswith("import OddOrder\nimport Lean\n"))
        self.assertIn("#[`OddOrder.agree, `OddOrder.main]", text)
        self.assertIn("(`OddOrder).isPrefixOf", text)
        with self.assertRaises(SystemExit):
            check_used.lean_source("OddOrder", ["OddOrder.main]; IO.println 1 --"])

    def test_report_keeps_only_names_that_the_source_declares(self):
        with tempfile.TemporaryDirectory() as tmp:
            declared = check_used.declared("odd-order", self.project(tmp))
        self.assertEqual(declared, {"OddOrder.aux": ("OddOrder/Lemmas.lean", 2),
                                    "OddOrder.agree": ("OddOrder/Lemmas.lean", 3)})
        output = "UNUSED OddOrder.aux\nUNUSED OddOrder.agree.eq_1\nUNUSED OddOrder.instInhabitedNat\nREACHED 12\n"
        self.assertEqual(check_used.dangling(declared, output), ([("OddOrder/Lemmas.lean", 2, "OddOrder.aux")], True))
        self.assertEqual(check_used.dangling(declared, "REACHED 3\n"), ([], True))
        self.assertEqual(check_used.dangling(declared, "error: unknown module\n"), ([], False))


if __name__ == "__main__":
    unittest.main()
