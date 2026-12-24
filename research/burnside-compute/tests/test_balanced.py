"""Independent syllable enumeration and literal replay for #863 (codex-1e9f)."""
import itertools
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parents[1]
J1 = "aabAABaBBabAbbABababABABaBabAbABabbabABBAB"
J2 = "aabABABaBBabAbABababABBABaBabAABabbabAbbAB"
RHO = "baabaBAbAA" * 5
P = "AABAAbaaBaabb" * 5
Q = "AABAAbbaaBaab"[::-1].swapcase() * 5


def rotations(w):
    return {w[k:]+w[:k] for k in range(len(w))}


def syllables(parts):
    # Use syllable tuples and arithmetic in Z/5 instead of letter runs.
    stack = []
    for g, n in parts:
        if stack and stack[-1][0] == g:
            n += stack.pop()[1]
        if n % 5:
            stack.append((g, n % 5))
    while len(stack) > 1 and stack[0][0] == stack[-1][0]:
        g, e = stack.pop()
        n = (e+stack[0][1]) % 5
        if n:
            stack[0] = (g, n)
        else:
            stack.pop(0)
    return tuple(stack)


def prices(seed):
    # Keep linear spellings of the relators, including cuts inside a run.
    def spell(w):
        return tuple((c.lower(), 1 if c.islower() else -1) for c in w)

    exceptional = {z for r in ("AABAb", "AABab", "AAbAB", "AAbaB")
                   for t in (r, r[::-1].swapcase()) for z in rotations(t)}
    bricks = []
    for n in range(2, 6):
        for letters in itertools.product("abAB", repeat=n):
            w = "".join(letters)
            if len(rotations(w)) < n:
                continue
            if any(w[k] == w[k-1].swapcase() or w[k] == w[k-1] == w[k-2] for k in range(n)):
                continue
            bricks.append((spell(w)*5, w in exceptional))
    parent = syllables(spell(seed))
    found = {}
    for rotation in rotations(parent):
        (g, n), rest = rotation[0], rotation[1:]
        for offset in range(5):
            for power, special in bricks:
                child = syllables(((g, offset),) + power + ((g, n-offset),) + rest)
                key = min(rotations(child), default=())
                if key != min(rotations(parent)):
                    found[key] = found.get(key, False) or special
    for word, special in found.items():
        normal = sum(min(e, 5-e) for _, e in word)
        scaled = sum(min(x, 5-x) for x in
                     ((e*(2 if g == "a" else 1)) % 5 for g, e in word))
        yield normal, min(normal, scaled), special


class TestBalanced(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if "BURNSIDE_TEST_BIN" in os.environ:
            cls.bin = Path(os.environ["BURNSIDE_TEST_BIN"]).resolve() / "balanced"
        else:
            tmp = tempfile.TemporaryDirectory()
            cls.addClassCleanup(tmp.cleanup)
            cls.bin = Path(tmp.name) / "balanced"
            subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-O2",
                            HERE / "engine/balanced.cpp", "-o", cls.bin], check=True)

    def invoke(self, a, b, *args, code=0):
        p = subprocess.run([self.bin, "--word", a, "--word-b", b, *map(str, args)],
                           capture_output=True, text=True)
        self.assertEqual(p.returncode, code, p.stderr)
        if code:
            self.assertFalse(p.stdout)
        return p

    def replay(self, proof, a, b, ok=True):
        cmd = [sys.executable, "-BO", HERE / "verifier/verify_cert.py", "--target", a,
               "--target-b", b, "--max-root-len", "5"]
        p = subprocess.run(cmd, input=proof, capture_output=True, text=True)
        self.assertEqual(p.returncode, 0 if ok else 1, p.stderr)
        return p.stdout

    def test_layer(self):
        for y in (P, Q):
            costs = list(prices(y))
            self.assertEqual(len(costs), 2784)
            self.assertEqual(min(a for a, b, t in costs if t), 79)
            self.assertEqual(min(b for a, b, t in costs if t), 61)
            for metric, i in [("balanced", 0), ("either", 1)]:
                for cap in (76, 88):
                    with self.subTest(y=y, metric=metric, cap=cap):
                        result = self.invoke(J2, y, "--metric", metric, "--cap", cap,
                                             "--depth", 1, "--width", 15000, code=1)
                        a, b, status = result.stderr.splitlines()
                        self.assertEqual(status, "NO_HIT")
                        rows = [json.loads(a), json.loads(b)]
                        self.assertFalse(any(row["truncated"] for row in rows))
                        ok = [c[2] for c in costs if c[i] <= cap]
                        self.assertEqual([(v["selected"], v["last_T"]) for v in rows],
                                         [(12528, 2160), (len(ok), sum(ok))])

    def test_j1(self):
        result = self.invoke(J1, RHO, "--width", 32, "--cap", 54, "--depth", 8,
                             "--metric", "literal")
        self.assertIn("cyclic peak 54", self.replay(result.stdout, J1, RHO))
        self.replay(result.stdout, J2, RHO, False)
        self.replay(result.stdout, J1, RHO.swapcase(), False)

    def test_lift(self):
        a, b = "aBaBBABAb", "ababbbAbAbb"
        proof = self.invoke(a, b, "--depth", 1, "--metric", "literal",
                            "--cap", 15, "--width", 2000).stdout
        self.assertIn("steps 1+3", self.replay(proof, a, b))
        self.replay(proof.replace("(B)^-5", "(b)^-5"), a, b, False)
        for a, b in [("aaabbAAA", "bb"), ("a"*5, ""), ("aaa", "AA"),
                     ("a", "a"), ("AABB" * 5, ""), ("aaBaa", "BA")]:
            with self.subTest(a=a, b=b):
                self.replay(self.invoke(a, b, "--depth", 1).stdout, a, b)

    def test_guides(self):
        sys.path.insert(0, str(HERE / "verifier"))
        import verify_cert as vc
        # Independently tabulate signed rotations, including opposite orientations.
        bins = ("AABAb", "AABab", "AAbAB", "AAbaB", "AABaB AAbab",
                "AAbAb BBaBa", "AABAB bbaba", "ABabb", "ABaBB",
                "ABAbb Babba", "ABBab", "ABBaB")
        lookup = {}
        for i, words in enumerate(bins):
            for word in words.split():
                for rotation in rotations(word):
                    lookup[rotation] = (i, 1)
                    lookup[vc.inv_word(rotation)] = (i, -1)
        self.assertEqual(len(lookup), 160)
        for guide, right, targets in (
                ("full1", P, ("401041044000", "104010440003")),
                ("full2", Q, ("104002040140", "401000304003"))):
            p = self.invoke(J2, right, "--metric", "either", "--width", 2,
                            "--cap", 210, "--depth", 7, "--guide", guide, "--trace", code=1)
            seen = set()
            for line in p.stderr.splitlines()[:-1]:
                row = json.loads(line)
                if "turns" not in row:
                    continue
                side = "AB".index(row["arm"])
                part = vc.parse_stream(row["turns"].splitlines())[3]["PATH " + row["arm"]]
                turns = part["cyc_turns"]
                start, end, _, _ = vc.replay_cyclic_chain(part["start"], turns, 5)
                self.assertEqual(start, vc.canon_cyc((J2, right)[side]))
                self.assertEqual(end, row["word"])
                counts = [0] * len(bins)
                for _, _, root, _ in turns:
                    if len(root) == 5:
                        i, sign = lookup[root]
                        counts[i] = (counts[i] + (-sign if side else sign)) % 5
                self.assertEqual("".join(map(str, counts)), targets[side])
                seen.add(side)
            self.assertEqual(seen, {0, 1})

    @unittest.skipUnless((HERE.parent / "burnside-5").is_dir(), "standalone engine copy")
    def test_powered(self):
        cmd = [sys.executable, "-BO", HERE / "verifier/lean_replay.py",
               "--target", J1, "--target-b", RHO, "--max-root-len", "5"]
        with tempfile.TemporaryDirectory() as tmp:
            cert = Path(tmp) / "control.cert"
            cert.write_text(self.invoke(J1, RHO, "--width", 32, "--cap", 54,
                                        "--depth", 8, "--metric", "literal").stdout)
            for base in (RHO[:10], "", RHO[:9], RHO[:10].swapcase()):
                result = subprocess.run(cmd + [cert, "--fifth-base", base],
                                        capture_output=True, text=True)
                if base == RHO[:10]:
                    self.assertEqual(result.returncode, 0, result.stderr)
                    self.assertIn("theorem powered", result.stdout)
                else:
                    self.assertEqual(result.returncode, 2)
                    self.assertFalse(result.stdout)

    def test_bounds_and_miss(self):
        for args in [("--cap", 0), ("--depth", -1), ("--metric", "other"),
                     ("--width", 1, "--width", 3), ("--guide", "--guide")]:
            self.invoke("a", "b", *args, code=2)
        self.invoke("c", "a", code=2)
        self.invoke("aaaaa", "", "--metric", "literal", "--cap", 4, code=2)
        self.invoke("a", "b", "--guide", "split", "--cap", 2, code=1)
        p = self.invoke(J2, P, "--metric", "either", "--width", 2,
                        "--cap", 76, "--depth", 1, "--guide", "split", code=1)
        self.assertTrue(json.loads(p.stderr.splitlines()[1])["truncated"])


if __name__ == "__main__":
    unittest.main()
