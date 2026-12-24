"""Literal all-turn graphs and independent certificate replay for #890 (codex-1e9f)."""
from functools import cache
import itertools
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parents[1]
ALPHABET = "abAB"


def normal(word, linear):
    # Cancel adjacent inverses directly, including across the cyclic seam.
    while True:
        before = word
        for c in ALPHABET:
            word = word.replace(c + c.swapcase(), "")
        if not linear and word and word[0] == word[-1].swapcase():
            word = word[1:-1]
        if word == before:
            break
    if linear or not word:
        return word
    return min((word[i:] + word[:i] for i in range(len(word))),
               key=lambda w: tuple(map(ALPHABET.index, w)))


@cache
def roots(period):
    # Full alphabet product, including all rotations and proper powers.
    return tuple("".join(w) for w in itertools.product(ALPHABET, repeat=period)
                 if all(w[i] != w[i-1].swapcase() for i in range(period)))


def graph(word, linear=False, percent=250, cap=None):
    start = normal(word, linear)
    if cap is None:
        cap = len(start)
    seen, todo, edges = {start}, [start], []
    while todo:
        src = todo.pop()
        # A match cannot exceed one lap, so larger periods fail the threshold.
        for p in range(1, 100 * len(src) // percent + 1):
            for root in roots(p):
                for i in range(len(src)):
                    right = src[i:] if linear else src[i:] + src[:i]
                    k = len(os.path.commonprefix((right, root * 5)))
                    if 100 * k < percent * p:
                        continue
                    # Insert in the unrotated word. Cancellation on either side
                    # of the cut can affect the final length.
                    dst = normal(src[:i] + root[::-1].swapcase() * 5 + src[i:], linear)
                    if len(dst) > cap:
                        continue
                    edges.append((src, i, root, k, dst))
                    if dst not in seen:
                        seen.add(dst)
                        todo.append(dst)
    return seen, edges


class TestAllTurns(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if "BURNSIDE_TEST_BIN" in os.environ:
            cls.bin = Path(os.environ["BURNSIDE_TEST_BIN"]).resolve() / "all_turns"
        else:
            tmp = tempfile.TemporaryDirectory()
            cls.addClassCleanup(tmp.cleanup)
            cls.bin = Path(tmp.name) / "all_turns"
            subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-O2",
                            HERE / "engine/all_turns.cpp", "-o", cls.bin], check=True)

    def invoke(self, *args, code):
        result = subprocess.run([self.bin, *map(str, args)], text=True,
                                capture_output=True, timeout=10)
        self.assertEqual(result.returncode, code, (args, result.stderr))
        status = ("SOLVED", "EXHAUSTED", "ERROR", "INCOMPLETE")[code]
        self.assertTrue(result.stderr.splitlines()[-1].startswith(status), result.stderr)
        if code in (1, 2):
            self.assertFalse(result.stdout)
        return result

    def replay(self, proof, word, linear):
        mode = "BIDIR_EQ" if linear else "COLLAPSE"
        self.assertIn("MODE: " + mode, proof)
        target = ["--lhs", word, "--rhs", ""] if linear else ["--target", word]
        replay = subprocess.run([sys.executable, "-BO", HERE / "verifier/verify_cert.py", *target],
                                input=proof, capture_output=True, text=True, timeout=10)
        self.assertEqual(replay.returncode, 0, (proof, replay.stderr))

    def check_graph(self, word, linear=False, percent=250, cap=None, limit=None, priority=False):
        states, edges = graph(word, linear, percent, cap)
        args = ["--word", word, "--trace"]
        if linear:
            args.append("--linear")
        if percent != 250:
            args.extend(["--min-percent", percent])
        if cap is not None:
            args.extend(["--maxlen", cap])
        if priority:
            args.append("--shortest-first")
        if limit is not None:
            args.extend(["--max-states", limit])
        result = self.invoke(*args, code=0 if "" in states else 1)
        # Compare as multisets. Distinct cuts can have the same endpoints,
        # and a transition to a previously visited state must still appear.
        expected = [f"EDGE {u or '-'} {i} {r} {k} {v or '-'}" for u, i, r, k, v in edges]
        *trace, summary = result.stderr.splitlines()
        self.assertCountEqual(trace, expected)
        for key, value in (("states", len(states)), ("expanded", len(states)), ("edges", len(edges)),
                           ("shortest", min(map(len, states))), ("proof", int("" in states))):
            self.assertIn(f"{key}={value}", summary.split())
        if "" in states:
            self.replay(result.stdout, word, linear)

    def test_complete_graphs(self):
        for word in ("ababa",         # exact half, two-way tie
                     "abaababa",      # competing half and seam-crossing period three
                     "abABabABab",    # signed period four
                     "aaaaaa",        # stop matching after five copies of a
                     "baaaaaB",       # interior deletion, then cancellation across the cut
                     "ab" * 5,        # proper power abab still eligible after a hit
                     "aaaaabbbbb",    # independent choices, converging two-turn proofs
                     "aA"):           # already freely empty
            for linear in (False, True):
                with self.subTest(word=word, linear=linear):
                    self.check_graph(word, linear)

    def test_growth(self):
        for linear in (False, True):
            with self.subTest(linear=linear):
                # Seven matched letters of period three give a length-eight child.
                self.check_graph("aBaaBaa", linear, 233, 8)
                self.check_graph("aBaaBaa", linear, 234, 8)
                self.check_graph("aBaaBaa", linear, 233, 7)
                # The default cap is computed after free reduction.
                self.check_graph("abaA", linear, 100)
                self.check_graph("abaA", linear, 100, 5)
        # The linear prefix abA fits once but is not a cyclically reduced root.
        self.check_graph("abA", True, 100, 6)

    def test_state_limit(self):
        # Repeated edges do not spend the state budget. A hit does not
        # excuse missing the third state (AAAAA).
        miss = self.invoke("--word", "ababa", "--max-states", 1, code=3)
        self.assertFalse(miss.stdout)
        self.assertIn("proof=0", miss.stderr.split())
        self.check_graph("ababa", limit=2)
        hit = self.invoke("--word", "aaaaa", "--max-states", 2, code=3)
        self.assertIn("proof=1", hit.stderr.split())
        self.assertIn("states=2", hit.stderr.split())
        self.replay(hit.stdout, "aaaaa", False)
        self.check_graph("aaaaa", limit=3)

    def test_half_and_competing_branches(self):
        # Every legal first move is a tie. A strictly decreasing solver stalls.
        w = "AABABAbababABABAbababABAB"
        r = self.invoke("--word", w, "--trace", code=0)
        self.replay(r.stdout, w, False)
        start = normal(w, False)
        moves = [line.split() for line in r.stderr.splitlines() if line.startswith("EDGE " + start + " ")]
        self.assertEqual(len(moves), 6)
        self.assertTrue(all(2 * int(row[4]) == 5 * len(row[3]) for row in moves))
        self.assertIn("states=23", r.stderr.split())
        # Two distinct terminal lengths. One greedy choice misses the other.
        self.check_graph("aaaabaab", priority=True)
        self.check_graph("ABBababbAb", percent=200, cap=11, priority=True)
        # A partial run reaching the empty word still returns exit 3.
        r = self.invoke("--word", "aaaaa", "--max-states", 2, "--shortest-first", code=3)
        self.replay(r.stdout, "aaaaa", False)

    def test_j1_peak(self):
        j1 = "aabAABaBBabAbbABababABABaBabAbABabbabABBAB"
        below = self.invoke("--word", j1, "--min-percent", 100, "--maxlen", 49,
                            "--shortest-first", code=1)
        for field in ("states=17403", "expanded=17403", "edges=323946", "shortest=42"):
            self.assertIn(field, below.stderr.split())
        hit = self.invoke("--word", j1, "--min-percent", 200, "--maxlen", 50,
                          "--shortest-first", "--max-states", 32768, code=3)
        self.replay(hit.stdout, j1, False)
        self.assertIn("proof=1", hit.stderr.split())
        self.assertEqual(hit.stdout.count("Turn "), 25)
        self.assertIn("-> len 50", hit.stdout)

    def test_j2_bounded(self):
        j2 = "aabABABaBBabAbABababABBABaBabAABabbabAbbAB"
        for order in ([], ["--shortest-first"]):
            result = self.invoke("--word", j2, "--min-percent", 175, "--maxlen", 48, *order, code=1)
            for field in ("states=1752", "expanded=1752", "edges=20702", "shortest=42"):
                self.assertIn(field, result.stderr.split())

    def test_bad_arguments(self):
        for args in (("--min-percent", 99), ("--min-percent", 251), ("--min-percent", "150x"),
                     ("--maxlen", 2), ("--max-states", 0), ("--max-states", -1),
                     ("--word", "aaa"), ("--unknown", 1)):
            with self.subTest(args=args):
                self.invoke("--word", "aaa", *args, code=2)
        self.invoke("--word", "abc", code=2)


if __name__ == "__main__":
    unittest.main()
