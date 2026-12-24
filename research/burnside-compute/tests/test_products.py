"""Reconstruct fifth powers, including known census products (codex-8e3d, #837)."""
import itertools
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(HERE / "verifier"))
import export_product as ep
from shorten_products import compact
import verify_cert as vc
from c5_product import lift_c5, power, spell


def inv(w):
    return w[::-1].swapcase()


def linear_half(w, factors):
    # Independently cancel a product from the left. Supply the actual lengths
    # to the linear verifier so every intermediate result is also checked.
    stack = list(reversed(w))
    turns = []
    for i, root in enumerate(factors, 1):
        for letter in root.swapcase()*5:
            if stack and stack[-1] == letter.swapcase():
                stack.pop()
            else:
                stack.append(letter)
        turns.append((i, 0, root, len(stack)))
    _, middle, changes, _ = vc.replay_linear_chain((len(w), w), turns)
    if middle != "".join(reversed(stack)):
        raise ValueError("wrong linear endpoint")
    return middle, [r for _,r in changes]


class TestProducts(unittest.TestCase):
    def split(self, target, roots, cut):
        l, left = linear_half(target, roots[:cut])
        r, right = linear_half("", [inv(w) for w in reversed(roots[cut:])])
        self.assertEqual(l, r)
        reconstructed = [inv(w) for w in left] + right[::-1]
        self.assertEqual(reconstructed, roots)
        ep.check_product(target, reconstructed)

    def test_opposite_norms(self):
        # burnside-factors/OppositeNorms.mjs. Test all six possible cuts
        # and a substitution by an adjacent conjugate pair.
        p, q, t, v = ("B"*i + "a" + "b"*i for i in range(1,5))
        u = p+t
        w, c = q + inv(t) + inv(q) + t, "A" + inv(u) + "a" + u
        roots = [ep.conjugate(h, r) for h,r in
                 [(q+v,"B"), (q+v,"bA"), ("A","aBB"), ("A","b"), ("A"+inv(u),"b")]]
        for mapping in ({"b":"b","B":"B"}, {"b":"Bab","B":"BAb"}):
            def sub(x):
                return vc.free_red(x.translate(str.maketrans(mapping)))
            target, factors = sub(w + inv(c)), list(map(sub, roots))
            for cut in range(6):
                self.split(target, factors, cut)
            with self.assertRaises(ValueError):
                ep.check_product(target, factors[::-1])

    @unittest.skipUnless((HERE.parent / "burnside-5").is_dir(), "standalone engine copy")
    def test_census_corpus(self):
        for name, count in (("burnside-5/data/Products.txt", 192),
                            ("burnside-wordsearch/census/known_products.txt", 3)):
            lines = (HERE.parent / name).read_text().splitlines()
            self.assertGreaterEqual(len(lines), count)
            for i, line in enumerate(lines):
                target, *roots = line.split()
                with self.subTest(source=name, row=i+1):
                    self.split(target, roots, len(roots)//2)

    def test_slides(self):
        # Hide a short product by sliding one root over its neighbour.
        for roots in (["b", "BBBBBa" + "b"*5], ["aaaaabAAAAA", "a"],
                      ["a", "b", "B", "A"]):
            x = vc.free_red("".join(w*5 for w in roots))
            self.assertEqual(ep.shorten(x, roots), ["a","b"] if x else [])
        self.assertEqual(compact("aaaaabbbbb b BBBBBabbbbb"), "aaaaabbbbb a b")
        self.assertEqual(compact("aaaaa a aA"), "aaaaa a")
        self.assertEqual(compact("aaaaa abBA abB bB"), "aaaaa a")
        for line in ("", "b", "aaaaabbbbb a B", "aaaaa a X x"):
            with self.subTest(line=line), self.assertRaises(ValueError):
                compact(line)

    def test_annotation_and_conjugated_start(self):
        proof = ("MODE: COLLAPSE\nStart (len 5): aaaaa\n"
                 "Turn 1: rot=0, mult by (a)^-5 -> len 0 (note\vhere)\n")
        self.assertEqual(ep.export("yxxxxxY", proof), ("baaaaaB", ["baB"]))
        with self.assertRaises(ValueError):
            ep.export("baaaaB", proof)

    def test_conjugacy_to_fifth(self):
        # y = (bbaB)^5. Both paths rotate and meet away from the identity.
        x = "baaaaaababaabbbbbaaaababa"
        y = "b" + "ba"*5 + "B"
        proof = ("MODE: BIDIR_CONJ\n[PATH A]\nStart (len 25): aaaaaababaabbbbbaaaababab\n"
                 "Turn 1: rot=4, mult by (a)^-5 -> len 20\n"
                 "[PATH B]\nStart (len 10): ababababab\n"
                 "Turn 1: rot=1, mult by (A)^-5 -> len 15\n"
                 "Turn 2: rot=2, mult by (B)^-5 -> len 20\n")
        xy = str.maketrans("abAB", "xyXY")
        target, roots = ep.export(x.translate(xy), proof, target_b=y.translate(xy))
        self.assertEqual((target, len(roots)), (x, 4))
        self.split(target, roots, 1)
        for a, b in ((x, None), (x, "a"*10), ("b"*5, y), (x, y.translate(xy))):
            with self.subTest(a=a, b=b), self.assertRaisesRegex(ValueError, "REJECTED"):
                ep.export(a, proof, target_b=b)
        with self.assertRaisesRegex(ValueError, "REJECTED"):
            ep.export(x, proof.replace("len 15", "len 13"), target_b=y)

        with tempfile.TemporaryDirectory() as td:
            cert = Path(td) / "joined.cert"
            cert.write_text(proof, encoding="utf-8")
            cmd = [sys.executable, "-BO", ep.__file__, "--target", x, "--target-b", y, cert]
            row = subprocess.check_output(cmd, text=True).split()
            self.assertEqual(row, [x, *roots])
            for extra in (["--c5"], ["--target-b", y]):
                error = subprocess.run(cmd + extra, capture_output=True)
                self.assertEqual((error.returncode, error.stdout), (2, b""))

    def test_conjugacy_requires_a_free_fifth(self):
        # A true conjugacy and a true product of fifths still need not give
        # a single fifth on the right, even when its length is divisible by 5.
        w = "aaaaabbbbb"
        proof = ("MODE: BIDIR_CONJ\n[PATH A]\nStart (len 10): aaaaabbbbb\n"
                 "[PATH B]\nStart (len 10): aaaaabbbbb\n")
        with self.assertRaisesRegex(ValueError, "fifth power in the free group"):
            ep.export(w, proof, target_b=w)

        # The empty word is a fifth. Its trivial root must not reach the output.
        proof = ("MODE: BIDIR_CONJ\n[PATH A]\nStart (len 5): aaaaa\n"
                 "Turn 1: rot=0, mult by (a)^-5 -> len 0\n"
                 "[PATH B]\nStart (len 0): \n")
        self.assertEqual(ep.export("aaaaa", proof, target_b=""), ("aaaaa", ["a"]))

    def test_signed_y_controls(self):
        # Both right seeds used in the J2 jobs, with conjugates of the
        # seeds themselves as positive controls on the left.
        for root in ("AABAAbaaBaabb", inv("AABAAbbaaBaab")):
            y = root * 5
            start = f"Start (len 65): {vc.canon_cyc(y)}\n"
            proof = f"MODE: BIDIR_CONJ\n[PATH A]\n{start}[PATH B]\n{start}"
            x = vc.free_red("ab" + y + "BA")
            self.assertEqual(ep.export(x, proof, target_b=y),
                             (x, [vc.free_red("ab" + root + "BA")]))

    def test_digit_targets_and_repeated_key(self):
        base = "MODE: C5BFS\nC5Start (len 10): 1111111111\n"
        loop = "C5Turn {}: A g=0 pre=1 b=2 bal=1 -> len 10 canon=1111111111\n"
        end = "C5Turn {}: P rot=0 mult=(BA)^5 -> len 0 canon=\n"
        proof = base + "".join(loop.format(i) for i in range(1,41)) + end.format(41)
        self.assertEqual(ep.export("34"*5, proof, c5=True), ("AAB"*5, ["AAB"]))

    def test_shear_lifts(self):
        # The image of (ab)^5 is the fifth power of the image of ab.
        # Undo its canonical spelling by a P turn at either parity.
        start = "11"*5
        for g, pre, b, bal in itertools.product(range(2), range(1,5), range(1,5), range(2)):
            x, y = "ab"[g], "ab"[1-g]
            block = x + power(y,b)
            part = inv(block)*(5-pre) if bal and pre>2 else block*pre
            image = (y+part if g else part+y)*5
            digits = vc.c5_canon(vc.c5_parse_word(image))
            a = ("A",1,g,pre,b,bal,len(digits),digits)
            for cut in range(2 if digits else 1):
                turns = [a]
                if digits:
                    w = spell(digits)
                    rotated = w[cut:] + w[:cut]
                    root = inv(rotated[:len(w)//5])
                    turns.append(("P",2,cut,root,0,""))
                with self.subTest(shear=a, cut=cut):
                    vc.replay_c5bfs_chain((10,start), turns)
                    for target in ("ab"*5, vc.free_red("a" + "Baa"*5 + "A")):
                        roots = lift_c5(target, start, turns)
                        ep.check_product(target, [r for r in roots if r])


if __name__ == "__main__":
    unittest.main()
