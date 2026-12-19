#!/usr/bin/env python3
"""Tests of scripts/make_arxiv.py; the last one checks that the upload of every project of this repository can be
assembled, so that every push checks it."""
import pathlib
import shutil
import subprocess
import sys
import tempfile
import unittest
import zipfile

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import make_arxiv  # noqa: E402
import projects  # noqa: E402

TEX = "\\documentclass{amsart}\n\\begin{document}\n\\input{sections/intro}\n\\end{document}\n"
FILES = {
    "main.tex": TEX, "sections/intro.tex": "Hello.\n", "README.md": "# Odd order\n",
    "lakefile.toml": 'name = "odd-order"\n', "OddOrder.lean": "import OddOrder.Statement\n",
    "OddOrder/Statement.lean": "namespace OddOrder\nend OddOrder\n", "Axioms.lean": "import OddOrder\n",
    "research/STATUS.md": "# ledger\n", "research/notes/draft.tex": "\\input{nowhere}\n",
}


def run(*args, cwd):
    return subprocess.run(args, cwd=cwd, check=True, capture_output=True, text=True).stdout


class Repository:
    """A temporary git repository with one project, `odd-order`, and the PDF script."""

    def __enter__(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = pathlib.Path(self.tmp.name)
        (self.root / "scripts").mkdir()
        shutil.copy(make_arxiv.ROOT / "scripts" / "build_pdf.sh", self.root / "scripts" / "build_pdf.sh")
        (self.root / "LICENSE").write_text("the licence\n")
        (self.root / ".gitignore").write_text("arxiv.zip\n.tex-build/\n")
        run("git", "init", "-q", cwd=self.root)
        self.write(FILES)
        self.stamp()
        self.commit()
        return self

    def __exit__(self, *exc):
        self.tmp.cleanup()

    def write(self, files):
        for rel, text in files.items():
            path = self.root / "odd-order" / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)

    def stamp(self):
        """A stand-in for the PDF that scripts/build_pdf.sh writes: only its stamp matters here."""
        stamp = make_arxiv.source_hash("odd-order", self.root)
        (self.root / "odd-order" / "main.pdf").write_bytes(f"%PDF /SourceHash ({stamp})".encode())

    def commit(self):
        run("git", "add", "-A", cwd=self.root)
        run("git", "-c", "user.name=t", "-c", "user.email=t@example.invalid", "commit", "-q", "-m", "c", cwd=self.root)
        return run("git", "rev-parse", "HEAD", cwd=self.root).strip()


class MakeArxiv(unittest.TestCase):
    def test_split(self):
        article, ancillary = make_arxiv.split(sorted([*FILES, "main.pdf", "figures/a.png", "refs.bib"]))
        self.assertEqual(article, ["figures/a.png", "main.tex", "refs.bib", "sections/intro.tex"])
        self.assertNotIn("main.pdf", ancillary)
        self.assertIn("research/notes/draft.tex", ancillary)
        self.assertIn("OddOrder/Statement.lean", ancillary)

    def test_named_files(self):
        text = ("\\input{a} % \\input{commented}\n\\bibliography{x, y}\\includegraphics[width=2cm]{figures/f}\n"
                "\\newcommand{\\in}[1]{\\input{#1}} 50\\% \\include{b}\n")
        self.assertEqual(make_arxiv.named_files(text), [("input", "a"), ("bibliography", "x"), ("bibliography", "y"),
                                                       ("includegraphics", "figures/f"), ("include", "b")])

    def test_a_complete_project_has_no_problem_and_packages(self):
        with Repository() as repo:
            self.assertEqual(make_arxiv.problems("odd-order", repo.root), [])
            errors, target = make_arxiv.build("odd-order", repo.root)
            self.assertEqual(errors, [])
            first = target.read_bytes()
            with zipfile.ZipFile(target) as archive:
                names = archive.namelist()
                revision = archive.read("anc/REVISION").decode().split()[0]
            self.assertEqual(names, sorted(names))
            self.assertEqual([n for n in names if not n.startswith("anc/")], ["main.tex", "sections/intro.tex"])
            for name in ("anc/LICENSE", "anc/OddOrder/Statement.lean", "anc/research/STATUS.md", "anc/README.md"):
                self.assertIn(name, names)
            self.assertNotIn("anc/main.pdf", names)
            self.assertEqual(revision, run("git", "rev-parse", "HEAD", cwd=repo.root).strip())
            self.assertEqual(make_arxiv.build("odd-order", repo.root)[1].read_bytes(), first)

    def test_the_revision_is_the_last_change_of_the_ancillary_files(self):
        with Repository() as repo:
            lean = run("git", "rev-parse", "HEAD", cwd=repo.root).strip()
            repo.write({"sections/intro.tex": f"The proof is at {lean}.\n"})
            repo.stamp()
            repo.commit()
            errors, target = make_arxiv.build("odd-order", repo.root)
            self.assertEqual(errors, [])
            with zipfile.ZipFile(target) as archive:
                self.assertEqual(archive.read("anc/REVISION").decode().split()[0], lean)
            repo.write({"main.tex": TEX + "% " + "0" * 40 + "\n"})
            repo.stamp()
            repo.commit()
            self.assertIn("main.tex cites the revision", make_arxiv.build("odd-order", repo.root)[0][0])

    def test_problems(self):
        with Repository() as repo:
            repo.write({"OddOrder/Statement.lean": "-- changed\n"})
            self.assertIn("uncommitted changes", make_arxiv.build("odd-order", repo.root)[0][0])
            repo.write({"main.tex": TEX.replace("intro", "missing")})
            found = make_arxiv.problems("odd-order", repo.root)
            self.assertEqual(len(found), 2, found)
            self.assertIn("main.pdf was not built from the current sources", found[0])
            self.assertIn("\\input{sections/missing} names a file that is not a tracked source", found[1])
            repo.write({"main.tex": TEX, "refs.bib": "", ".tex-build/x": "", "main.aux": ""})
            repo.stamp()
            run("git", "add", "-A", "-f", cwd=repo.root)
            found = make_arxiv.problems("odd-order", repo.root)
            self.assertEqual(sorted(f.split(" is a build")[0] for f in found), [".tex-build/x", "main.aux"])
            found = make_arxiv.build("odd-order", repo.root)[0]
            self.assertTrue(any("main.bbl is missing" in f for f in found), found)

    def test_every_project_of_this_repository_can_be_packaged(self):
        for name in projects.projects():
            self.assertEqual(make_arxiv.problems(name), [], name)


if __name__ == "__main__":
    unittest.main()
