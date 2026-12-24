"""Independent checks for the finiteness filters (codex-8e3d, #837)."""
from collections import Counter
import itertools
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "finiteness"))
import gems
import sos_pincer
import target_net as tn


def orbit(rel):
    for w in (rel, [g ^ 2 for g in reversed(rel)]):
        for i in range(len(w)):
            yield w[i:] + w[:i]


class TestFinitenessOracles(unittest.TestCase):
    def test_j1_j2_short_substrings_do_not_identify_a_target(self):
        def counts(w, k):
            return Counter((w+w)[i:i+k] for i in range(len(w)))

        hww = tn.HWWCollector()
        for aut in ("abAB", "aBAb", "AbaB", "ABab", "baBA", "BAba", "bABa", "BabA"):
            translate = str.maketrans("abAB", aut)
            a, b = (w.translate(translate) for w in (tn.J1_WORD, tn.J2_WORD))
            self.assertTrue(hww.is_trivial(a) and hww.is_trivial(b))
            for k in range(1,5):
                self.assertEqual(counts(a,k), counts(b,k))
            self.assertNotEqual(counts(a,5), counts(b,5))
            self.assertNotEqual(tn.canon_c5(tn.to_syl(a)), tn.canon_c5(tn.to_syl(b)))

    def test_j2_grid_permutations(self):
        # Five conjugates of abAB. Changing the assignment of the four
        # nonzero columns preserves the exponent sums and every cell type.
        hww = tn.HWWCollector()
        survivors = []
        for perm in itertools.permutations(range(1, 5)):
            w = "".join("B"*i + "a" + "b"*j + "abAB" + "B"*j + "A" + "b"*i
                        for i, j in enumerate((0,) + perm))
            if hww.is_trivial(w):
                survivors.append(perm)
                self.assertEqual(tn.canon_c5(tn.to_syl(w)), tn.canon_c5(tn.to_syl(tn.J2_WORD)))
        self.assertEqual(survivors, [(3, 1, 4, 2)])

    def test_cosets_after_late_coincidences(self):
        # v u^-1 v = 1 gives u = v², so <u> contains v = u³.
        # With [u,v] instead, the group is C5 x C5 by abelianization.
        for rel, index in (([1, 2, 1], 1), ([2, 3, 0, 1], 5)):
            for spelling in orbit(rel):
                with self.subTest(rel=spelling):
                    self.assertEqual(tn.forced_todd_coxeter_closes([spelling], 100), (True, index))

    def test_heisenberg_relations_and_budget(self):
        # Central [u,v] gives normal forms u^a v^b [u,v]^c, realized in UT3(F5).
        comm = [2, 3, 0, 1]
        inv = [g ^ 2 for g in reversed(comm)]
        rels = [inv + [g ^ 2] + comm + [g] for g in (0, 1)]
        for a, b in zip(orbit(rels[0]), reversed(list(orbit(rels[1])))):
            with self.subTest(a=a, b=b):
                self.assertEqual(tn.forced_todd_coxeter_closes([a, b], 1000), (True, 25))
        self.assertFalse(tn.forced_todd_coxeter_closes(rels, 24)[0])

    def test_coset_input_domain(self):
        for g in (-4, -1, 4, True, 1.0, 'u'):
            with self.subTest(g=g), self.assertRaises(ValueError):
                tn.forced_todd_coxeter_closes([[g]], 50)
        for limit in (False, 0, -1, 1.5):
            with self.subTest(limit=limit), self.assertRaises(ValueError):
                tn.forced_todd_coxeter_closes([[1]], limit)

    def test_long_periods(self):
        word = 'abABaBABAbABabaBab' * 5
        for w in (word, word[::-1].swapcase()):
            for i in range(18):
                syl = tn.to_syl(w[i:] + w[:i])
                self.assertEqual(len(syl), 90)
                self.assertEqual(gems.SyllableCascade.reduce_via_neutral_cascade(syl), [])
        self.assertTrue(gems.SyllableCascade.reduce_via_neutral_cascade(tn.to_syl(word + "a")))

    def test_sos_coefficients_and_quotient(self):
        # X,Y sum the four nonidentity balanced powers of c,d respectively.
        # L = 128 - 40(X+Y) + 3(X+Y)^2. In R each X² becomes 4+3X.
        hww = tn.HWWCollector()
        images = []
        for balanced in (True, False):
            *_, op = sos_pincer.build_operator_L_exact(use_short_p5=balanced)
            if balanced:
                self.assertEqual(Counter(op.values()), {152: 1, -34: 4, -37: 4, 6: 4, 3: 36})
                self.assertEqual(op, {w[::-1].swapcase(): c for w, c in op.items()})
            image = Counter()
            for word, coeff in op.items():
                image[hww.eval_word(word)] += coeff
            self.assertEqual(Counter(image.values()), {152: 1, -31: 8, 3: 32})
            self.assertEqual(sum(image.values()), 0)
            images.append(dict(image))
        self.assertEqual(*images)

    def test_bf37_all_frames(self):
        area = gems.BF37AffineG4.projected_double_area
        roots = [''.join(r) for n in range(1, 5) for r in itertools.product("abAB", repeat=n)
                 if all(x.swapcase() != y for x, y in zip(r, r[1:]))]
        self.assertEqual(len(roots), 160)
        for frame in itertools.product(range(5), repeat=3):
            for root in roots:
                self.assertEqual(area(root * 5, frame), 0, (root, frame))
        self.assertTrue(any(area(tn.J2_WORD, frame) for frame in itertools.product(range(5), repeat=3)))


if __name__ == "__main__":
    unittest.main()
