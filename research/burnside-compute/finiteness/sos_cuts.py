"""Audit SOS collision pilots against the original marked words. codex-8e3d, #906.

No numerical optimization or quotient oracle is trusted. See docs/SOSCuts.md.
"""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
import json
from pathlib import Path
import subprocess

from sos_pincer import build_c_d_words
from target_net import (HWWCollector, cyc_red, forced_todd_coxeter_closes,
                        free_red, inv_w, to_syl)

# Recorded representatives of the coefficient classes in the pilot. Capitals
# mean inverse. Retain the unbalanced spelling in W60 for exact free replay.
PAIRS = {
    "fin_SOS_L52": ("CDDCd", "DCC"),
    "fin_SOS_W60": ("ccdccc", "cddCD"),
    "fin_SOS_LW62": ("ccddcdd", "DCC"),
}
CD = str.maketrans("cdCD", "abAB")


def expand(word):
    c, d = build_c_d_words()
    letters = {"c": c, "C": inv_w(c), "d": d, "D": inv_w(d)}
    return free_red("".join(letters[z] for z in word))


def cyclic_key(w):
    w = cyc_red(w)
    return min((v[i:] + v[:i] for v in (w, inv_w(w)) for i in range(len(w))), default="")


def magnus3(w):
    """Nonconstant coefficients of degree <=3, modulo five, on c and d."""
    out = {"": 1}
    for ch in w:
        if ch not in "cdCD":
            raise ValueError("expected a word on c,d")
        # (1+X)^5 = 1 through degree three.
        for _ in range(1 if ch.islower() else 4):
            for k, v in list(out.items()):
                if len(k) < 3:
                    name = k + ch.lower()
                    out[name] = (out.get(name, 0) + v) % 5
    return {k: v for k, v in out.items() if k and v}


def audit_xy(job, hww):
    """Verify the changed marking, the fixed cut and the literal seed exchange."""
    x, y = "c", "Cd"
    digits = "11224433"
    blocks = [z*e if e <= 2 else inv_w(z)*(5-e)
              for z, e in zip((x, y)*4, map(int, digits))]
    u = "CDCDcD"
    w = u + inv_w(u[::-1])
    if free_red("".join(blocks)) != w[7:] + w[:7] or magnus3(w):
        raise ValueError("wrong class-three or eight-turn bridge")
    rotated = blocks[2:] + blocks[:2]
    gap = abs(price("".join(rotated[:4]), "L", 2) - price(inv_w("".join(rotated[4:])), "L", 2))
    lhs, rhs = job["lhs"], job["rhs"]
    target = cyc_red(expand(w))
    if (job["mode"] != "bidir-eq" or not gap or not hww.is_trivial(target)
            or len(lhs) != 39 or len(rhs) != 39 or lhs+inv_w(rhs) != target[32:]+target[:32]):
        raise ValueError("incorrect 39+39 target")
    for a, b in ((lhs, rhs), (rhs, lhs)):
        if free_red("A" + a.translate(str.maketrans("abAB", "AbaB")) + "A") != b:
            raise ValueError("incorrect forward mirror")
    return {"id": job["id"], "target": target, "turns": digits, "L_gap": str(gap)}


def price(word, target, twist):
    """Average of four vector states, evaluated over Q[Z/5] before averaging."""
    if target not in ("L", "W") or twist not in range(1, 5):
        raise ValueError("invalid spectral target or twist")
    t = F(11, 15)
    p = t*t if target == "L" else F(217, 600)
    # Coordinates on (u, sqrt(p) v), with inner product <u,v> = sqrt(p).
    # At phase z, C = P + z(I-P), D = Q + z^twist(I-Q).
    x, y = [0]*5, [0]*5
    x[0], y[0] = (1, 1/t) if target == "L" else (1, 0)
    for letter in reversed(word):
        if letter not in "cdCD":
            raise ValueError("expected a word on c,d")
        is_c = letter.lower() == "c"
        e = (1 if is_c else twist) * (1 if letter.islower() else -1)
        if is_c:
            x = [x[i] + p*(y[i]-y[(i-e) % 5]) for i in range(5)]
            y = [y[(i-e) % 5] for i in range(5)]
        else:
            y = [y[i] + x[i]-x[(i-e) % 5] for i in range(5)]
            x = [x[(i-e) % 5] for i in range(5)]

    def avg(v):
        return F(5*v[0]-sum(v), 4)

    return (avg(x)+t*avg(y))/2 if target == "L" else avg(x)+p*avg(y)


def census():
    """Enumerate all distinct pure names in v2, grouped by the Heisenberg image."""
    powers = (("c", "cc", "CC", "C"), ("d", "dd", "DD", "D"))
    groups = defaultdict(list)
    groups[0, 0, 0].append("")
    for length in range(1, 5):
        for start in range(2):
            for blocks in product(*(powers[(start+i) % 2] for i in range(length))):
                w = "".join(blocks)
                x = y = z = 0
                for a in w:
                    step = 1 if a.islower() else -1
                    if a.lower() == "c":
                        x += step
                    else:
                        y += step
                        z += step*x
                groups[x % 5, y % 5, z % 5].append(w)
    counts = Counter()
    for bucket in groups.values():
        for u, v in combinations(bucket, 2):
            counts[len(to_syl((u+inv_w(v)).translate(CD)))] += 1
    return sum(map(len, groups.values())), len(groups), dict(counts)


def audit(job, hww):
    """Check a literal pilot, the implication of a hit, and two separating states."""
    left, right = PAIRS[job["id"]]
    diff = free_red(expand(left) + inv_w(expand(right)))
    w = cyclic_key(diff)
    if (job["mode"] != "collapse" or job["word"] != w or job["len"] != len(w)
            or not w or not hww.is_trivial(w)):
        raise ValueError("pilot does not match the marked SOS collision")
    # The cyclic relation on c,d alone is an input to a *forced* coset
    # enumeration. Re-run it for each marking, without rescaling either letter.
    syl = to_syl((left+inv_w(right)).translate(CD))
    rel = [g + 2*(e > 2) for g, e in syl for _ in range(min(e, 5-e))]
    if len(syl) != 6 or not rel:
        raise ValueError("expected a nontrivial six-syllable relation")
    closed, index = forced_todd_coxeter_closes([rel], max_cosets=7500)
    if not closed:
        raise ValueError("no forced index bound")
    gaps = {}
    for target in ("L", "W"):
        gap = abs(price(left, target, 2) - price(right, target, 2))
        if not gap:
            raise ValueError("cut does not separate the chosen dual state")
        gaps[target] = str(gap)
    return {"id": job["id"], "target": w, "lhs": expand(left), "rhs": expand(right),
            "index_bound_if_hit": index, "dual_gaps": gaps}


def shortlist(binary, target):
    """Numerical suggestions only. Ties can differ across platforms."""
    raw = subprocess.check_output([binary, "--basis", "v2", "--target", target,
                                   "--iters", "500", "--denom", "30000"])
    report = json.loads(raw)
    if (report["oracle_r25_diagnostic"] is not False or report["target"] != target
            or report["basis_mode"] != "v2" or report["num_classes"] != 681):
        raise ValueError("unexpected SDP report")
    return {cyclic_key(cut["lhs"] + inv_w(cut["rhs"])) for cut in report["top_dual_cuts"]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--solver", help="optional path to a fresh sos_sdp executable")
    args = parser.parse_args()
    file = Path(__file__).resolve().parents[1] / "fleet/campaign.json"
    jobs = json.loads(file.read_text())["extra_jobs"]
    pilots = [j for j in jobs if j["id"] in PAIRS]
    if [j["id"] for j in pilots] != list(PAIRS):
        raise ValueError("missing, duplicate or reordered pilots")
    hww = HWWCollector()
    print("names, images, pairs by cyclic syllable count", census())
    for job in pilots:
        print(json.dumps(audit(job, hww), sort_keys=True))
    xy, = [j for j in jobs if j["id"] == "fin_SOS_XY78"]
    print(json.dumps(audit_xy(xy, hww), sort_keys=True))
    if args.solver:
        l, w = (shortlist(args.solver, t) for t in ("L", "W"))
        for target, pool in (("L", l), ("W", w), ("both", l & w)):
            print("numerical shortlist", target, min(pool, key=lambda x: (len(x), x), default=None))


if __name__ == "__main__":
    main()
