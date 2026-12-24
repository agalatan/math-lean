"""Literal replay and statement binding for #853 (codex-3b5a)."""
from pathlib import Path
import os
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "verifier"))
from lean_replay import compress, extract, source

ROOT = Path(__file__).resolve().parents[3]


def inv(word):
    return word[::-1].swapcase()


def reduce_word(word):
    stack = []
    for c in word:
        if stack and stack[-1] == c.swapcase():
            stack.pop()
        else:
            stack.append(c)
    return "".join(stack)


class TestLeanReplay(unittest.TestCase):
    def check_literal(self, proof, expected, **claim):
        left, right, witness, roots = extract(proof, **claim)
        self.assertEqual((left, right), expected)
        product = "".join(root * 5 for root in roots)
        self.assertLessEqual(set(product + witness), set("abAB"))
        self.assertEqual(reduce_word(left), reduce_word(product + witness + right + inv(witness)))
        steps = list(compress(roots))
        self.assertEqual(reduce_word("".join(g for g, _ in steps)), "")
        mixed = "".join(g + c*5 for g, c in steps)
        self.assertEqual(reduce_word(mixed), reduce_word(product))
        return witness

    def test_two_sided_conjugacy(self):
        # Cyclic lengths 12 and 17 rule out free conjugacy. Both paths meet at ab.
        left = "aAa" + "ba"*5 + "abA"
        right = "b"*6 + "ab"*5 + "baBbB"
        proof = ("MODE: BIDIR_CONJ\n"
                 "[PATH A]\nStart (len 12): aabbabababab\n"
                 "Turn 1: rot=3, mult by (ba)^-5 -> len 2\n"
                 "[PATH B]\nStart (len 17): abababababbabbbbb\n"
                 "Turn 1: rot=12, mult by (b)^-5 -> len 12\n"
                 "Turn 2: rot=1, mult by (ab)^-5 -> len 2\n")
        for a, b in ((left, right), ("b" + left + "B", "a" + right + "A")):
            with self.subTest(a=a, b=b):
                self.assertTrue(self.check_literal(proof, (a, b), target=a, target_b=b, max_root_len=2))
        for a, b, bound in ((inv(left), right, 2), (left, inv(right), 2), (left, right, 1)):
            with self.subTest(a=a, b=b, bound=bound), self.assertRaises(ValueError):
                extract(proof, target=a, target_b=b, max_root_len=bound)

    def test_equality(self):
        proof = ("MODE: BIDIR_EQ\n"
                 "[PATH LHS]\nStart (len 7): abbbbbb\n"
                 "LinearTurn 1: pos=1, insert (b)^-5 -> len 2\n"
                 "[PATH RHS]\nStart (len 7): aaaaaab\n"
                 "LinearTurn 1: pos=1, insert (a)^-5 -> len 2\n")
        self.assertEqual(self.check_literal(proof, ("bBabbbbbb", "aaaaaabaA"),
                                            lhs="yYxyyyyyy", rhs="xxxxxxyxX"), "")
        with self.assertRaises(ValueError):
            extract(proof, lhs="abbbbbb", rhs="baaaaaa")

    @unittest.skipUnless((ROOT / "research" / "burnside-5").is_dir(), "standalone engine copy")
    def test_freely_trivial_base(self):
        from lean_replay import powered_source
        right = "aA" * 5
        for left, start in ((right, "Start (len 0): "),
                            ("bbbbb", "Start (len 5): bbbbb\n"
                             "LinearTurn 1: pos=0, insert (b)^-5 -> len 0")):
            with self.subTest(left=left):
                proof = ("MODE: BIDIR_EQ\n[PATH LHS]\n" + start +
                         "\n[PATH RHS]\nStart (len 0): \n")
                x, y, t, roots = extract(proof, lhs=left, rhs=right, max_root_len=1)
                result = powered_source(x, y, t, roots, "aA")
                self.assertIn("theorem powered", result)
                self.assertIn(f'lhsWord.map encode = "{left}".toList', result)
                for bad in ("", "bB", "a", "Aa"):
                    with self.assertRaises(ValueError):
                        powered_source(x, y, t, roots, bad)
        # Omitting the last root must never bypass the free reduction check.
        with self.assertRaisesRegex(ValueError, "literal product mismatch"):
            powered_source("b", right, "ab", [], "aA")

    def test_collapse(self):
        proof = ("MODE: COLLAPSE\nStart (len 5): aaaaa\n"
                 "Turn 1: rot=0, mult by (a)^-5 -> len 0\n")
        self.check_literal(proof, ("baaaaaBaA", ""), target="yxxxxxYxX")
        with self.assertRaises(ValueError):
            extract(proof, target="AAAAA")

    def test_mirror(self):
        proof = ("MODE: MIRROR\nMIRROR_AUT: BAba\n" +
                 "".join(f"[PATH {i}]\nStart (len 10): ababababab\n"
                         "Turn 1: rot=0, mult by (ab)^-5 -> len 0\n" for i in [1, 2]))
        word = "aAb" + "ab"*5 + "B"
        self.check_literal(proof, (word, ""), target=word)
        with self.assertRaises(ValueError):
            extract(proof, target=word, target_b="")

    @unittest.skipUnless((ROOT / "research/burnside-5").is_dir(), "standalone engine copy")
    def test_source_words(self):
        for bad in ['a"b', "a b", "a\n#check True"]:
            with self.assertRaises(ValueError):
                source("a", "", "", [bad])
        out = source("aAa", "a", "", [])
        self.assertIn('lhsWord.map encode = "aAa".toList', out)
        self.assertIn("theorem gaps :", out)
        self.assertIn("theorem checked :", out)

    @unittest.skipUnless(os.environ.get("BURNSIDE_LEAN_REPLAY") == "1", "opt-in Lean test")
    def test_kernel(self):
        def check(text):
            proof.write_text(text, encoding="utf-8")
            return subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", str(proof)],
                                  cwd=ROOT / "template", capture_output=True, text=True)
        with tempfile.TemporaryDirectory() as work:
            proof = Path(work) / "Replay.lean"
            ok = check(source("baaaaa", "b", "b", ["baB"]))
            self.assertEqual(ok.returncode, 0, ok.stdout + ok.stderr)
            self.assertIn("CampaignReplay.exponentFive", ok.stdout)
            self.assertNotIn("sorryAx", ok.stdout)
            # Fake a=1 using only a nontrivial gap. The literal check still passes.
            bad = check(source("a", "", "", []).replace("  ([], [])]", "  ([a], [])]"))
            self.assertNotEqual(bad.returncode, 0)
            self.assertIn("replay (erase steps) [] = []", bad.stdout + bad.stderr)

    def test_c5(self):
        proof = ("MODE: C5BFS\nC5Start (len 10): 1111111111\n"
                 "C5Turn 1: P rot=0 mult=(BA)^5 -> len 0 canon=\n")
        self.check_literal(proof, ("AAB"*5, ""), c5_target="34"*5)
        self.check_literal(proof, ("aAb" + "aaabbbb"*5 + "B", ""),
                           c5_target="xXy" + "xxxyyyy"*5 + "Y")
        with self.assertRaises(ValueError):
            extract(proof, c5_target="ab"*4)


if __name__ == "__main__":
    unittest.main()
