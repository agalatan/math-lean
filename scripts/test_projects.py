#!/usr/bin/env python3
"""Tests of scripts/projects.py (routing), scripts/check_sources.py and scripts/check_axioms.py."""
import pathlib
import sys
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import check_axioms  # noqa: E402
import check_sources  # noqa: E402
import new_project  # noqa: E402
import projects  # noqa: E402

NAMES = ["odd-order", "template"]


def route(*paths):
    return projects.route(paths, NAMES, lambda project: True)


class RouteTests(unittest.TestCase):
    def test_lean_source_concerns_its_project_only(self):
        self.assertEqual(route("odd-order/OddOrder/Basic.lean"), (["odd-order"], []))

    def test_lake_files_and_axiom_lists_start_the_lean_check(self):
        for rel in ("lakefile.toml", "lake-manifest.json", "lean-toolchain", "Axioms.lean", "axioms/required.txt",
                    "tools/gen.py", "data/table.json"):
            self.assertEqual(route(f"template/{rel}"), (["template"], []), rel)

    def test_article_sources_start_the_article_only(self):
        for rel in ("main.tex", "sections/intro.tex", "refs.bib", "figures/cayley.pdf", "main.pdf"):
            self.assertEqual(route(f"template/{rel}"), ([], ["template"]), rel)

    def test_notes_start_nothing(self):
        self.assertEqual(route("template/README.md", "template/project.toml", "template/research/STATUS.md", "template/research/code/scan.py",
                               "template/research/notes/draft.tex", "README.md", "AGENTS.md", "docs/RESEARCH.md"),
                         ([], []))

    def test_shared_files_concern_every_project(self):
        self.assertEqual(route(".github/workflows/check.yml"), (NAMES, NAMES))
        self.assertEqual(route("scripts/check_axioms.py"), (NAMES, []))
        self.assertEqual(route("scripts/build_pdf.sh"), ([], NAMES))

    def test_other_scripts_start_no_project(self):
        self.assertEqual(route("scripts/sync_master.sh", ".github/workflows/land.yml"), ([], []))

    def test_projects_without_an_article_are_not_listed_for_tex(self):
        self.assertEqual(projects.route([".github/workflows/check.yml"], NAMES, lambda p: p == "template"),
                         (NAMES, ["template"]))

    def test_the_research_folder_is_not_a_project_and_starts_nothing(self):
        import tempfile
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            for name in ("odd-order", "research", "research/attempt"):
                (root / name).mkdir(parents=True)
                (root / name / "lakefile.toml").write_text('name = "x"\n')
            self.assertEqual(projects.projects(root), ["odd-order"])
        self.assertEqual(route("research/README.md", "research/attempt/Attempt/Basic.lean",
                               "research/attempt/lakefile.toml", "research/attempt/draft.tex"), ([], []))

    def test_names(self):
        for good in ("odd-order", "p3", "burnside-2-generator"):
            self.assertTrue(projects.NAME.match(good), good)
        for bad in ("OddOrder", "odd_order", "-odd", "odd-", "3p", "odd--order"):
            self.assertFalse(projects.NAME.match(bad), bad)
        self.assertEqual(new_project.camel("burnside-2-generator"), "Burnside2Generator")


class SourceTests(unittest.TestCase):
    def found(self, text, allow_native=False):
        return [what for _, what in check_sources.findings(text, allow_native)]

    def test_clean(self):
        self.assertEqual(self.found("theorem t : True := trivial\n"), [])

    def test_forbidden(self):
        self.assertEqual(self.found("theorem t : False := by\n  sorry\n"), ["sorry"])
        self.assertEqual(self.found("axiom choice' : False\n"), ["axiom"])
        self.assertEqual(self.found("private axiom c : False\n"), ["axiom"])
        self.assertEqual(self.found("@[implemented_by f] def g := 1\n"), ["implemented_by"])
        self.assertEqual(self.found("unsafe def g := 1\n"), ["unsafe"])
        self.assertEqual(self.found("theorem t : 2 + 2 = 4 := by native_decide\n"), ["native_decide"])
        self.assertEqual(self.found("set_option debug.skipKernelTC true\n"),
                         ["debug.skipKernelTC", "set_option debug.skipKernelTC"])

    def test_line_numbers(self):
        self.assertEqual(check_sources.findings("/- a\n b -/\ntheorem t : False := by\n  sorry\n", False), [(4, "sorry")])

    def test_comments_and_strings_are_not_code(self):
        self.assertEqual(self.found("-- no sorry here\n/- an axiom /- nested sorry -/ unsafe -/\n"
                                    'def s := "sorry \\" unsafe"\n/-- uses native_decide -/\ndef x := 1\n'), [])

    def test_identifiers_containing_the_words(self):
        self.assertEqual(self.found("theorem sorry_free (axiomatic unsafe' : Nat) : True := trivial\n"), [])

    def test_native_only_when_the_project_opts_in(self):
        self.assertEqual(self.found("theorem t : 2 + 2 = 4 := by native_decide\n", allow_native=True), [])

    def test_options(self):
        self.assertEqual(self.found("set_option maxHeartbeats 400000 in\nset_option linter.unusedVariables false\n"), [])
        self.assertEqual(self.found("set_option pp.all true\n"), ["set_option pp.all"])


AXIOMS_LEAN = "import T\n#print axioms T.main\n#print axioms T.aux\n"
REPORT = ("'T.main' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n"
          "'T.aux' does not depend on any axioms\n")


class AxiomTests(unittest.TestCase):
    def errors(self, report=REPORT, required=("T.main",), native=(), source=AXIOMS_LEAN):
        return check_axioms.check(source, list(required), list(native), report)[1]

    def test_ok(self):
        lines, errors = check_axioms.check(AXIOMS_LEAN, ["T.main"], [], REPORT)
        self.assertEqual(errors, [])
        self.assertEqual(lines, ["T.main: Classical.choice, Quot.sound, propext", "T.aux: no axioms"])

    def test_missing_report(self):
        self.assertEqual(self.errors(report="'T.main' does not depend on any axioms\n"), ["no axiom report for T.aux"])

    def test_required_theorem_must_be_requested(self):
        self.assertIn("Axioms.lean omits the required theorem T.other", self.errors(required=("T.main", "T.other")))

    def test_empty_required_list(self):
        self.assertTrue(any("required.txt" in e for e in self.errors(required=())))

    def test_sorry_and_foreign_axioms(self):
        bad = REPORT.replace("propext,", "propext, sorryAx, T.myAxiom,")
        self.assertEqual(self.errors(report=bad), ["T.main depends on axioms that are not accepted: T.myAxiom, sorryAx"])
        self.assertEqual(self.errors(report=bad, native=("T.myAxiom",)),
                         ["T.main depends on axioms that are not accepted: sorryAx"])

    def test_native_facts_exact_and_by_prefix(self):
        report = REPORT.replace("propext,", "propext, T.fact._native.native_decide.ax_1_1,")
        self.assertEqual(self.errors(report=report, native=("T.fact.*",)), [])
        self.assertEqual(self.errors(report=report, native=("T.fact._native.native_decide.ax_1_1",)), [])
        self.assertEqual(self.errors(native=("T.unused",)), ["axioms/native.txt names T.unused, which no reported theorem uses"])

    def test_unrequested_report(self):
        self.assertEqual(self.errors(report=REPORT + "'T.extra' does not depend on any axioms\n"),
                         ["report for T.extra, which Axioms.lean does not request"])


if __name__ == "__main__":
    unittest.main()
