#!/usr/bin/env python3
"""Tests of the structure rules of scripts/check_projects.py, on small projects written to a temporary folder."""
import pathlib
import sys
import tempfile
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import check_projects  # noqa: E402

BASE = {
    "lakefile.toml": 'name = "odd-order"\n[[lean_lib]]\nname = "OddOrder"\n',
    "README.md": "", "project.toml": 'title = "T"\nsubject = "S"\nstage = "proved"\n', "lean-toolchain": "", "lake-manifest.json": "{}",
    "OddOrder.lean": "import OddOrder.MainResult\n",
    "OddOrder/Statement.lean": "import Mathlib.Algebra.Group.Defs\nnamespace OddOrder\ndef Claim : Prop := True\n"
                               "end OddOrder\n",
    "OddOrder/Lemmas.lean": "import OddOrder.Statement\nnamespace OddOrder\ntheorem aux : True := trivial\n"
                            "end OddOrder\n",
    "OddOrder/MainResult.lean": "import OddOrder.Lemmas\nnamespace OddOrder\ntheorem main : Claim := trivial\n"
                                "end OddOrder\n",
    "Axioms.lean": "import OddOrder\n#print axioms OddOrder.main\n",
    "axioms/required.txt": "OddOrder.main\n",
}


def errors(changes=None, remove=()):
    files = {**BASE, **(changes or {})}
    with tempfile.TemporaryDirectory() as tmp:
        root = pathlib.Path(tmp)
        for rel, text in files.items():
            if rel in remove:
                continue
            path = root / "odd-order" / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
        return [e.split(": ", 1)[1] for e in check_projects.check("odd-order", root)]


class Structure(unittest.TestCase):
    def assertOne(self, found, fragment):
        self.assertEqual(len(found), 1, found)
        self.assertIn(fragment, found[0])

    def test_a_well_formed_project_passes(self):
        self.assertEqual(errors(), [])

    def test_a_project_that_is_only_its_statement_passes(self):
        self.assertEqual(errors({"OddOrder.lean": "import OddOrder.Statement\n",
                                 "OddOrder/Statement.lean": "namespace OddOrder\ntheorem scaffold : True := trivial\n"
                                                            "end OddOrder\n",
                                 "Axioms.lean": "import OddOrder\n#print axioms OddOrder.scaffold\n",
                                 "axioms/required.txt": "OddOrder.scaffold\n",
                                 "project.toml": 'title = "T"\nsubject = "S"\nstage = "statement"\n'},
                                remove=("OddOrder/Lemmas.lean", "OddOrder/MainResult.lean")), [])

    def test_the_statement_is_required(self):
        found = errors({"OddOrder/Lemmas.lean": "namespace OddOrder\ntheorem aux : True := trivial\nend OddOrder\n"},
                       remove=("OddOrder/Statement.lean",))
        self.assertOne(found, "missing OddOrder/Statement.lean")

    def test_the_statement_imports_only_mathlib_and_itself(self):
        ok = errors({"OddOrder/Statement.lean": "import Mathlib\nimport OddOrder.Statement.Defs\n",
                     "OddOrder/Statement/Defs.lean": "import Mathlib.Order.Basic\nnamespace OddOrder\n"
                                                     "def Claim : Prop := True\nend OddOrder\n"})
        self.assertEqual(ok, [])
        for bad in ("OddOrder.Lemmas", "Batteries.Data.List", "Std"):
            found = errors({"OddOrder/Statement.lean": f"import {bad}\nnamespace OddOrder\n"
                                                       "def Claim : Prop := True\nend OddOrder\n",
                            "OddOrder/Lemmas.lean": "namespace OddOrder\ntheorem aux : True := trivial\n"
                                                    "end OddOrder\n",
                            "OddOrder/MainResult.lean": "import OddOrder.Statement\n"
                                                        + BASE["OddOrder/MainResult.lean"]})
            self.assertOne(found, f"the statement imports {bad}")

    def test_a_module_that_the_main_result_does_not_use_is_refused(self):
        found = errors({"OddOrder.lean": "import OddOrder.MainResult\nimport OddOrder.Extra\n",
                        "OddOrder/Extra.lean": "import OddOrder.Lemmas\nnamespace OddOrder\n"
                                               "theorem extra : True := trivial\nend OddOrder\n"})
        self.assertOne(found, "OddOrder.MainResult does not use OddOrder.Extra")

    def test_an_import_in_a_comment_does_not_count(self):
        found = errors({"OddOrder/Extra.lean": "namespace OddOrder\ntheorem extra : True := trivial\nend OddOrder\n",
                        "OddOrder/MainResult.lean": BASE["OddOrder/MainResult.lean"] + "/-\nimport OddOrder.Extra\n-/\n"})
        self.assertOne(found, "does not use OddOrder.Extra")

    def test_declarations_live_in_the_namespace_of_the_library(self):
        for text, name in (("theorem aux : True := trivial\n", "aux"),
                           ("namespace Odd\ntheorem aux : True := trivial\nend Odd\n", "Odd.aux"),
                           ("namespace OddOrder\nend OddOrder\n@[simp] private def helper := 1\n", "helper"),
                           ("namespace OddOrder\ntheorem _root_.Nat.aux : True := trivial\nend OddOrder\n",
                            "Nat.aux")):
            found = errors({"OddOrder/Lemmas.lean": "import OddOrder.Statement\n" + text})
            self.assertOne(found, f"{name} is outside the namespace OddOrder")
        for text in ("theorem OddOrder.aux : True := trivial\n",
                     "namespace OddOrder.Inner\ntheorem aux : True := trivial\nend OddOrder.Inner\n",
                     "namespace OddOrder\nsection\nnamespace Inner\ntheorem aux : True := trivial\nend Inner\n"
                     "end\ninstance : Inhabited Nat := ⟨0⟩\nend OddOrder\n",
                     "namespace OddOrder\n/- theorem aux : True -/\n-- def bare := 1\nend OddOrder\n"):
            self.assertEqual(errors({"OddOrder/Lemmas.lean": "import OddOrder.Statement\n" + text}), [], text)

    def test_for_mathlib_keeps_mathlib_namespaces(self):
        found = errors({"OddOrder/Lemmas.lean": "import OddOrder.Statement\nimport OddOrder.ForMathlib.Subgroup\n",
                        "OddOrder/ForMathlib/Subgroup.lean": "namespace Subgroup\ntheorem aux : True := trivial\n"
                                                             "end Subgroup\n"})
        self.assertEqual(found, [])

    def test_print_axioms_belongs_in_the_report(self):
        found = errors({"OddOrder/Lemmas.lean": BASE["OddOrder/Lemmas.lean"] + "#print axioms OddOrder.aux\n"})
        self.assertOne(found, "`#print axioms` belongs in Axioms.lean only")
        self.assertEqual(errors({"OddOrder/Lemmas.lean": BASE["OddOrder/Lemmas.lean"] + "-- #print axioms aux\n"}), [])

    def test_required_theorems_are_declared_in_the_main_result(self):
        found = errors({"Axioms.lean": "import OddOrder\n#print axioms OddOrder.main\n#print axioms OddOrder.aux\n",
                        "axioms/required.txt": "OddOrder.main\nOddOrder.aux\n"})
        self.assertOne(found, "names OddOrder.aux, which OddOrder/MainResult.lean does not declare")

    def test_a_project_has_no_research_folder(self):
        self.assertOne(errors({"research/STATUS.md": "# ledger\n"}), "a project has no research/ folder")

    def test_project_toml(self):
        def toml(text):
            return errors({"project.toml": text})

        self.assertOne(errors(remove=("project.toml",)), "missing project.toml")
        self.assertEqual(toml('title = "T"\nsubject = "S"\nstage = "published"\narxiv = "2612.01234"\n'), [])
        self.assertEqual(toml('title = "T"\nsubject = "S"\nstage = "proving"\n'), [])
        self.assertOne(toml('title = "T"\nsubject = "S"\nstage = "statement"\n'), "MainResult.lean exists")
        self.assertOne(toml('title = "T"\nsubject = "S"\nstage = "done"\n'), "stage must be one of")
        self.assertOne(toml('title = "T"\nsubject = "a | b"\nstage = "proved"\n'), "subject must be one")
        self.assertOne(toml('title = "T"\nsubject = "S"\nstage = "published"\n'), "needs arxiv")
        self.assertOne(toml('title = "T"\nsubject = "S"\nstage = "proved"\narxiv = "2612.01234"\n'), "arxiv is given")
        self.assertOne(toml('title = "T"\nsubject = "S"\nstage = "proved"\nowner = "x"\n'), "unknown key owner")
        self.assertOne(toml('title = \n'), "not valid TOML")
        self.assertOne(errors({"OddOrder.lean": "import OddOrder.Statement\nimport OddOrder.Lemmas\n",
                               "Axioms.lean": "import OddOrder\n#print axioms OddOrder.Claim\n",
                               "axioms/required.txt": "OddOrder.Claim\n"},
                              remove=("OddOrder/MainResult.lean",)), "there is no MainResult.lean")

    def test_the_index_of_projects(self):
        import index
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            for name, extra in (("odd-order", 'stage = "published"\narxiv = "2612.01234"\n'),
                                ("burnside", 'stage = "statement"\n')):
                lib = "".join(word.capitalize() for word in name.split("-"))
                (root / name / lib).mkdir(parents=True)
                (root / name / "lakefile.toml").write_text(f'name = "{name}"\n[[lean_lib]]\nname = "{lib}"\n')
                (root / name / "project.toml").write_text(f'title = "T"\nsubject = "About {name}"\n{extra}')
            (root / "odd-order" / "OddOrder" / "MainResult.lean").write_text("")
            readme = root / "README.md"
            readme.write_text(f"# x\n{index.BEGIN}\nold\n{index.END}\nafter\n")
            self.assertIn("not current", index.stale(root))
            readme.write_text(index.rendered(readme.read_text(), root))
            self.assertIsNone(index.stale(root))
            self.assertEqual(readme.read_text(), f"# x\n{index.BEGIN}\n| folder | subject | stage |\n|---|---|---|\n"
                             "| [`burnside/`](burnside/README.md) | About burnside | statement only |\n"
                             "| [`odd-order/`](odd-order/README.md) | About odd-order |"
                             " [arXiv:2612.01234](https://arxiv.org/abs/2612.01234) |\n"
                             f"{index.END}\nafter\n")
            readme.write_text("no markers\n")
            self.assertIn("needs the lines", index.stale(root))

    def test_article_structure(self):
        good = ("\\author{A}\\begin{abstract}x\\end{abstract}\n\\appendix\\section{The Lean formalization}\\label{app:lean}\n"
                + "".join(f"\\subsection{{{t}}}\n" for t in check_projects.LEAN_SUBSECTIONS)
                + "Main: \\lean{OddOrder.main}. % \\lean{OddOrder.commented}\n\\section*{Use of AI tools}\nText.\n")

        def article(text, **changes):
            return errors({"main.tex": text, "main.pdf": "", **changes})

        self.assertEqual(article(good), [])
        self.assertOne(article(good.replace("\\section*{Use of AI tools}", "")), "missing the section")
        self.assertOne(article(good.replace("\\author{A}", "")), "missing an \\author line")
        self.assertOne(article(good.replace("\\subsection{What is trusted}\n", "")), "needs \\subsection{What is trusted}")
        swapped = good.replace("\\subsection{The statement}\n", "").replace(
            "Main:", "\\subsection{The statement}\nMain:")
        self.assertEqual([e.split("needs ")[1].split(",")[0] for e in article(swapped)],
                         [f"\\subsection{{{t}}}" for t in check_projects.LEAN_SUBSECTIONS[1:]])
        self.assertOne(article(good.replace("OddOrder.main}", "OddOrder.aux}")
                               + "\\lean{OddOrder.main}"), "\\lean{OddOrder.aux} has no `#print axioms` line")
        self.assertOne(article(good.replace("\\lean{OddOrder.main}", "the theorem")),
                       "the main result OddOrder.main is not cited")
        moved = good.replace("\\section*{Use of AI tools}\nText.\n", "").replace(
            "\\appendix", "\\section*{Use of AI tools}\n\\appendix")
        self.assertOne(article(moved), "comes after the appendix on Lean")
        self.assertEqual(len(article("\\begin{document}x\\end{document}")), 6)

    def test_unsigned_article_is_noted(self):
        def noted(text):
            with tempfile.TemporaryDirectory() as tmp:
                (pathlib.Path(tmp) / "odd-order").mkdir()
                (pathlib.Path(tmp) / "odd-order" / "main.tex").write_text(text)
                return [n for n in check_projects.notes("odd-order", pathlib.Path(tmp)) if "not signed" in n]

        self.assertEqual(len(noted("\\author{}\n\\email{a}")), 1)
        self.assertEqual(len(noted("\\author{A B}\n")), 1)
        self.assertEqual(noted("\\author{A B}\n\\email{a}\n"), [])

    def test_notes(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            (root / "odd-order" / "OddOrder").mkdir(parents=True)
            (root / "odd-order" / "OddOrder" / "Big.lean").write_text(
                "namespace OddOrder\ntheorem theorem2 : True := trivial\ntheorem paper_main : True := trivial\n"
                "theorem order_two : True := trivial\n" + "\n" * 600)
            found = check_projects.notes("odd-order", root)
        self.assertEqual(len(found), 3, found)
        self.assertIn("lines", found[0])
        self.assertIn("OddOrder.theorem2", found[1])
        self.assertIn("OddOrder.paper_main", found[2])


if __name__ == "__main__":
    unittest.main()
