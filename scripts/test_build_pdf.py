#!/usr/bin/env python3
"""Tests of scripts/build_pdf.sh --hash: which files are the sources of an article (no TeX needed)."""
import pathlib
import shutil
import subprocess
import tempfile
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]


class SourceHashTests(unittest.TestCase):
    def setUp(self):
        self.tmp = pathlib.Path(tempfile.mkdtemp())
        (self.tmp / "scripts").mkdir()
        shutil.copy(ROOT / "scripts/build_pdf.sh", self.tmp / "scripts/build_pdf.sh")
        self.project = self.tmp / "demo"
        (self.project / "research").mkdir(parents=True)
        (self.project / "main.tex").write_text("\\documentclass{article}\\begin{document}x\\end{document}\n")
        self.addCleanup(shutil.rmtree, self.tmp)

    def hash(self):
        out = subprocess.run(["bash", str(self.tmp / "scripts/build_pdf.sh"), "--hash", "demo"],
                             check=True, capture_output=True, text=True).stdout.strip()
        self.assertRegex(out, r"^[0-9a-f]{64}$")
        return out

    def test_article_sources_change_the_hash(self):
        seen = {self.hash()}
        for rel, text in (("main.tex", "changed"), ("refs.bib", "@book{a}"), ("sections/one.tex", "x"),
                          ("figures/plot.pdf", "%PDF"), ("local.sty", "x")):
            path = self.project / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
            h = self.hash()
            self.assertNotIn(h, seen, rel)
            seen.add(h)

    def test_a_rename_changes_the_hash(self):
        (self.project / "a.tex").write_text("x")
        before = self.hash()
        (self.project / "a.tex").rename(self.project / "b.tex")
        self.assertNotEqual(before, self.hash())

    def test_other_files_do_not_change_the_hash(self):
        before = self.hash()
        for rel in ("README.md", "research/notes.tex", "research/STATUS.md", "main.pdf", "Demo.lean",
                    ".tex-build/main.aux", ".lake/build/x.tex"):
            path = self.project / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text("x")
        self.assertEqual(before, self.hash())

    def test_a_project_without_an_article_is_refused(self):
        (self.project / "main.tex").unlink()
        run = subprocess.run(["bash", str(self.tmp / "scripts/build_pdf.sh"), "--hash", "demo"], capture_output=True)
        self.assertEqual(run.returncode, 2)


if __name__ == "__main__":
    unittest.main()
