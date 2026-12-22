# codex-8e3d, #633
"""Exact arithmetic in PADDEDLENGTH.md. The planar reductions are on paper."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from runpy import run_path


def junctions():
    # At a P corner put a sign on its incoming outward ray. The outgoing
    # outward ray has the opposite sign. A PP ray with a turn must match.
    # At S the two outward turns at the next type have opposite signs.
    m = 2500
    edge = F(1, 1000)
    assert F(7, 4*m) <= edge
    pp = 7 * (2 * F(101, 100) + F(10, m))
    assert pp == F(14168, 1000)
    ps = 2 * (6 + edge)
    one_ps = (6 + edge) / 2
    assert max(pp, ps) <= 15
    ppp = pps = 0
    for a, b, c in product((-1, 1), repeat=3):
        long = (-a == b, -b == c, -c == a)
        assert not all(long)
        ppp = max(ppp, sum(pp if match else edge for match in long))
        # For PPS the last corner is S. Choose c to encode its first
        # outward sign, relative to the P sign at the next type.
        cost = pp if long[0] else edge
        pps = max(pps, cost + sum(ps if match else one_ps for match in long[1:]))
    ppc = pp + 2 * F(9, 2)
    print("PPP, PPS, PPC upper bounds:", ppp, pps, ppc)
    assert max(ppp, pps, ppc) < 30
    assert 7 * 100 - 60 >= 6 * 100


def spelling():
    w = "aabABABaBBabAbABababABBABaBabAABabbabAbbAB"
    assert len(w) == 42
    positive = w.replace("A", "aaaa").replace("B", "bbbb")
    assert set(positive) == set("ab")
    assert all(positive.count(a) % 5 == 0 for a in "ab")
    assert len(positive) == 105
    print("J2 signed and positive lengths:", len(w), len(positive))


if __name__ == "__main__":
    run_path(str(Path(__file__).with_name("adian-endpoints.py")), run_name="__main__")
    junctions()
    spelling()
