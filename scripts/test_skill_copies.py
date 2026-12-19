#!/usr/bin/env python3
"""The skill exists once per agent tool: `.claude/skills/` for Claude sessions, `.agents/skills/` for Codex and
others. The copies must be the same file, so that no family works from older rules: edit one, copy it to the other."""
import pathlib
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
COPIES = (".claude/skills/math-lean/SKILL.md", ".agents/skills/math-lean/SKILL.md")


class SkillCopies(unittest.TestCase):
    def test_copies_are_identical(self):
        first = (ROOT / COPIES[0]).read_bytes()
        for other in COPIES[1:]:
            self.assertEqual(first, (ROOT / other).read_bytes(), f"{other} differs from {COPIES[0]}: copy it over")


if __name__ == "__main__":
    unittest.main()
