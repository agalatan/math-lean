#!/usr/bin/env python3
"""Find inverse-conjugacy proofs in all_turns discovery trees. codex-1e9f, #910.

Print a BIDIR_EQ certificate for --lhs WORD --rhs ''. The tree is a search
hint only. Check the literal product before emission and replay separately.
"""
import argparse
from array import array
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "verifier"))
import export_product as ep
from c5_product import corrections, power
from verify_cert import free_red as red, inv_word as inv, canon_cyc


def normal(w):
    """Return h,c such that w = h c h^-1 in D = C5 * C5."""
    s = []
    for a in w:
        if s and s[-1] == a.swapcase():
            s.pop()
        elif len(s) >= 2 and s[-1] == s[-2] == a:
            s[-2:] = [a.swapcase()] * 2
        else:
            s.append(a)
    w = "".join(s)
    i, j = 0, len(w)
    while j-i > 1 and w[i] == w[j-1].swapcase():
        i += 1
        j -= 1
    h, c = w[:i], w[i:j]
    # At equal signs merge a cyclic run of 3 or 4 copies. A run
    # of 2 needs no change, since we allow rotations inside a run.
    if len(c) > 2 and c[0] == c[-1]:
        a = c[0]
        left, right = 1 + (c[1] == a), 1 + (c[-2] == a)
        if left + right >= 3:
            h += a * left
            c = c[left:-right] + a.swapcase() * (5-left-right)
    # This order is local to the index. Search paths retain the verifier's order.
    if not c:
        return "", ""
    first = min(c)
    v = min(c[k:] + c[:k] for k, a in enumerate(c) if a == first)
    return h + c[:(c+c).index(v)], v


def mapping(a, b):
    return str.maketrans({"a": a, "A": inv(a), "b": b, "B": inv(b)})


def images():
    # Factor permutations and nonzero powers, then short shears.
    for i, j in product(range(1, 5), repeat=2):
        yield power("a", i), power("b", j)
        yield power("b", i), power("a", j)
    for i, j, k in product((1, -1), (1, -1), range(1, 5)):
        a, b = power("a", i), power("b", j)
        yield a + power("b", k), b
        yield a, b + power("a", k)


def symmetries(x):
    # A shear need not descend to D. Substitute on the specified spelling.
    base = normal(x)[1]
    opposite = normal(inv(x))[1]
    for a, b in images():
        v = normal(x.translate(mapping(a, b)))[1]
        if v == base or v == opposite:
            yield a, b, v == base


def read_tree(stream, seed):
    if stream.readline().split() != ["PARENTS", seed or "-"]:
        raise ValueError("expected the cyclic --parents header for this target")
    nodes = array("Q", [0, 0, 0])
    forms = {normal(seed)[1]: 0}
    for line in stream:
        fields = line.split()
        if len(fields) != 5 or fields[0] != "NODE":
            break
        parent, cut, period = map(int, fields[1:4])
        word = "" if fields[4] == "-" else fields[4]
        n = len(nodes) // 3
        if not (0 <= parent < n and cut >= 0 and period > 0) or set(word) - set("abAB"):
            raise ValueError("invalid node")
        nodes.extend((parent, cut, period))
        forms.setdefault(normal(word)[1], n)
    else:
        raise ValueError("missing graph summary")
    if (len(fields) < 2 or fields[0] not in ("INCOMPLETE", "EXHAUSTED", "SOLVED")
            or fields[1] != f"states={len(nodes)//3}" or stream.read().strip()):
        raise ValueError("invalid graph summary")
    print(f"input={fields[0]} states={len(nodes)//3} classes={len(forms)}", file=sys.stderr)
    return nodes, forms


def find_join(seed, forms):
    # At both ends track the sign of the seed, never quotient by inversion.
    # A sign + arm starts at x, a sign - arm at x^-1. Try both orientations.
    maps = [(a, b, same, mapping(a, b)) for a, b, same in symmetries(seed)]
    pos, neg = {}, {}
    for t, i in forms.items():
        matches = []
        for a, b, same, phi in maps:
            for reverse in (False, True):
                w = inv(t) if reverse else t
                c = normal(w.translate(phi))[1]
                desc = i, a, b, reverse
                if same != reverse:
                    if c[:len(c)//5]*5 == c:  # includes the empty class
                        return None, desc
                    pos.setdefault(c, desc)
                else:
                    neg.setdefault(c, desc)
                if c in pos and c in neg:
                    matches.append((neg[c], pos[c]))
        if matches:
            # At the first matching node prefer a single path and short maps.
            def cost(pair):
                left, right = pair
                size = sum(len(a)+len(b) for _, a, b, _ in pair)
                return left[0] != right[0], size, right[1:] != ("a", "b", False), pair
            return min(matches, key=cost)
    return None


def convert(w):
    """Write w = product(r^5) h c h^-1 in the free group."""
    h, c = normal(w)
    return corrections(red(w + ep.conjugate(h, inv(c)))), h, c


def move(h, roots):
    return [ep.conjugate(h, r) for r in roots]


def nearest(h, w):
    # h w^k is another conjugator for w. Shorten it before recording a root.
    if not w:
        return ""
    while True:
        t = min(red(h+w), red(h+inv(w)), key=len)
        if len(t) >= len(h):
            return h
        h = t


def arm(x, nodes, i):
    path = []
    while i:
        i, cut, period = nodes[3*i:3*i+3]
        path.append((cut, period))
    h, w = ep.normalize(x)
    roots = []
    for cut, period in reversed(path):
        if cut >= len(w) or period > len(w):
            raise ValueError("turn exceeds parent word")
        v = w[cut:] + w[:cut]
        h = nearest(red(h+w[:cut]), v)
        r = v[:period]
        roots.append(ep.conjugate(h, r))
        prefix, w = ep.normalize(inv(r)*5 + v)
        h = red(h+prefix)
    extra, v, c = convert(w)
    return roots + move(h, extra), nearest(red(h+v), c), c


def transport(x, nodes, desc, sign):
    """Return R,u,c with x^sign = R u c u^-1 in F. R is a product of fifths."""
    i, a, b, reverse = desc
    phi = mapping(a, b)
    r, u, e = arm(x, nodes, i)
    # x^-1 = R^-1 (x u) e^-1 (x u)^-1 before the substitution.
    if reverse:
        r, u, e = ep.inverse_product(r), red(x+u), inv(e)
    # psi(x) = A f c f^-1, after collecting generator powers.
    extra, p, c = convert(e.translate(phi))
    h = red(u.translate(phi))
    mapped = [red(w.translate(phi)) for w in r] + move(h, extra)
    f = red(h+p)
    # psi(x) = P y x^sign y^-1. Compute P in F, including all corrections.
    psi = (inv(x) if reverse else x).translate(phi)
    target = x if sign == 1 else inv(x)
    y = red(normal(psi)[0] + inv(normal(target)[0]))
    seed = corrections(red(psi + ep.conjugate(y, inv(target))))
    return move(inv(y), ep.inverse_product(seed) + mapped), red(inv(y)+f), c


def lift(x, nodes, pair):
    """Eliminate an inverse meeting using only literal fifth powers."""
    left, right = pair
    s, v, d = transport(x, nodes, right, 1)
    if left is None:
        root = d[:len(d)//5]
        if root*5 != d:
            raise ValueError("unreproducible fifth")
        return s + [ep.conjugate(v, root)]
    r, u, e = transport(x, nodes, left, -1)
    if e != d:
        raise ValueError("unreproducible endpoint match")
    # x = S y R^-1 y^-1 y x^-1 y^-1. Thus Z=x y x y^-1.
    y = red(v+inv(u))
    z = s + move(y, ep.inverse_product(r))
    # (xy)^2 = Z y^2, so x=(xy)^5 (y^-2 Z^-1)^2 y^-1.
    back = ep.inverse_product(z)
    return [red(x+y)] + move(inv(y)*2, back) + [inv(y)] + move(y, back)


def certificate(x, roots):
    roots = [r for r in roots if r]
    ep.check_product(x, roots)
    w = x
    lines = ["MODE: BIDIR_EQ", "[PATH LHS]", f"Start (len {len(w)}): {w}"]
    for k, r in enumerate(roots, 1):
        w = red(inv(r)*5 + w)
        lines.append(f"LinearTurn {k}: pos=0, insert ({r})^-5 -> len {len(w)}")
    if w:
        raise ValueError("incomplete product")
    lines += ["[PATH RHS]", "Start (len 0): "]
    return "\n".join(lines)


def search(x, stream):
    seed = canon_cyc(x)
    nodes, forms = read_tree(stream, seed)
    if "" in forms:
        roots, _, c = arm(x, nodes, forms[""])
        if c:
            raise ValueError("claimed empty class does not replay")
        print(f"empty class at {forms['']}", file=sys.stderr)
        return certificate(x, roots)
    hit = find_join(seed, forms)
    if hit is None:
        return None
    roots = lift(x, nodes, hit)
    print(f"negative={hit[0]} positive={hit[1]}", file=sys.stderr)
    return certificate(x, roots)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--word", required=True, action="append")
    parser.add_argument("tree", type=Path)
    args = parser.parse_args()
    if len(args.word) != 1 or set(args.word[0]) - set("abAB"):
        parser.error("supply one word in abAB")
    try:
        with args.tree.open() as stream:
            proof = search(red(args.word[0]), stream)
    except (OSError, ValueError, OverflowError) as err:
        parser.error(str(err))
    if proof is None:
        print("NO_JOIN", file=sys.stderr)
        return 1
    print(proof)
    return 0


if __name__ == "__main__":
    sys.exit(main())
