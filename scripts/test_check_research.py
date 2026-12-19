#!/usr/bin/env python3
"""Tests of scripts/check_research.py and of the README that the scaffolding writes; the last one checks the
research/ folder of this repository, so that every push checks it."""
import datetime
import pathlib
import sys
import tempfile
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import check_research  # noqa: E402
import research_readme  # noqa: E402

GOOD = research_readme.readme("Girth", "Random tuples of large girth", "claude-b21e", datetime.date(2026, 12, 19), "parked")


def problems(files, index=True):
    with tempfile.TemporaryDirectory() as tmp:
        root = pathlib.Path(tmp)
        for rel, content in files.items():
            path = root / "research" / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(content if isinstance(content, bytes) else content.encode())
        readme = root / "research" / "README.md"
        if not readme.exists():
            readme.write_text(f"# r\n{check_research.BEGIN}\n{check_research.END}\n")
            files = {**files, "README.md": ""}
        if index:
            check_research.write(root, sorted(files))
        return check_research.problems(root, sorted(files)), readme.read_text()


class Research(unittest.TestCase):
    def assertOne(self, found, fragment):
        self.assertEqual(len(found), 1, found)
        self.assertIn(fragment, found[0])

    def test_the_scaffold_passes_and_is_indexed(self):
        found, readme = problems({"girth/README.md": GOOD, "girth/Girth/Basic.lean": "theorem t : True := by sorry\n"})
        self.assertEqual(found, [])
        self.assertIn("| [`girth/`](girth/README.md) | Random tuples of large girth | parked |"
                      " claude-b21e, 19 December 2026 |", readme)

    def test_a_stale_index(self):
        found, _ = problems({"girth/README.md": GOOD}, index=False)
        self.assertOne(found, "the index in research/README.md is not current")

    def test_readme_rules(self):
        self.assertOne(problems({"girth/notes.md": "x"})[0], "no README.md")
        self.assertOne(problems({"girth/README.md": GOOD.replace("- **State:** parked", "State: parked")})[0],
                       "no `- **State:** …` line")
        self.assertOne(problems({"girth/README.md": GOOD.replace("parked", "done")})[0], "the state is")
        for state in ("active", "absorbed into odd-order", "record of `odd-order`"):
            self.assertEqual(problems({"girth/README.md": GOOD.replace("parked", state)})[0], [], state)
        self.assertOne(problems({"Girth_2/README.md": GOOD})[0], "lower-case words joined by hyphens")
        self.assertOne(problems({"girth/README.md": GOOD, "stray.md": "x"})[0], "only README.md and sub-folders")

    def test_file_rules(self):
        self.assertOne(problems({"girth/README.md": GOOD, "girth/.lake/build/x.olean": "x"})[0], "build product")
        self.assertOne(problems({"girth/README.md": GOOD, "girth/paper.pdf": b"%PDF\0\1"})[0], "binary file")
        self.assertOne(problems({"girth/README.md": GOOD, "girth/data.txt": "x" * 300_001})[0], "above 300000")

    def test_the_record_of_a_project(self):
        text = research_readme.readme("The record of the project odd-order", "The ledger of odd-order", "codex-0a1b",
                                      datetime.date(2026, 1, 2), "record of odd-order", record_of="odd-order")
        self.assertEqual(check_research.fields(text), {"What": "The ledger of odd-order",
                                                       "Deposited by": "codex-0a1b, 2 January 2026",
                                                       "State": "record of odd-order"})
        self.assertIn("(../../odd-order/README.md)", text)

    def test_the_research_folder_of_this_repository(self):
        self.assertEqual(check_research.problems(), [])


if __name__ == "__main__":
    unittest.main()
