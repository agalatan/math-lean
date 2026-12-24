#!/usr/bin/env python3
"""Turn a verified cyclic or C5BFS path into a literal product in F(a,b).

codex-8e3d, #837. Print one line compatible with census/check_products.py.
No small-root bound is claimed for a mirror conversion. The final step uses
the fifth-power law on the inversion conjugator and its product with the target.
For BIDIR_CONJ, --target-b must itself be a fifth power in F (codex-8e3d, #855).
"""
import argparse
import io
from pathlib import Path
import subprocess
import sys

import verify_cert as vc
from c5_product import lift_c5, spell
from verify_cert import free_red as red, inv_word as inv


def conjugate(g, word):
    return red(g + word + inv(g))


def normalize(word):
    """Return h, c with word = h c h^-1 in F and c cyclically canonical."""
    w = red(word)
    c = vc.cyc_red(w)
    k = (len(w) - len(c)) // 2
    least = vc.least_rot(c)
    offset = (c + c).index(least)
    return w[:k] + c[:offset], least


def path(target, turns):
    """Maintain target = (product of fifths) h current h^-1."""
    h, current = normalize(target)
    roots = []
    for _, offset, s, _ in turns:
        h = red(h + current[:offset])
        roots.append(conjugate(h, s))
        prefix, current = normalize(inv(s)*5 + current[offset:] + current[:offset])
        h = red(h + prefix)
    return roots, h, current


def inverse_product(roots):
    return [inv(r) for r in reversed(roots)]


def join_product(y, left, right):
    """Eliminate a common cyclic endpoint when the right target y is z^5."""
    # A reduced fifth is a conjugate of five copies of a cyclically reduced
    # word. Rotating that core preserves the repetition, including for y = 1.
    prefix, core = normalize(y)
    base = core[:len(core) // 5]
    if base * 5 != core:
        raise ValueError("--target-b must be a fifth power in the free group")
    z = conjugate(prefix, base)
    # x = R u E u^-1 and z^5 = S v E v^-1 imply x = R t S^-1 z^5 t^-1.
    r, u, e = left
    s, v, d = right
    if e != d:
        raise ValueError("conjugacy paths have different endpoints")
    t = red(u + inv(v))
    return r + [conjugate(t, w) for w in inverse_product(s) + [z]]


def mirror_product(x, aut, left, right):
    """Eliminate a conjugacy between x and x^-1 using explicit fifths."""
    def phi(w):
        return vc.apply_wb2_aut(aut, w)

    # x = R u E u^-1 = S v D v^-1. Write phi(E) = a D a^-1
    # and phi(x) = h x^-1 h^-1, retaining all changes of basepoint.
    r, u, e = left
    s, v, d = right
    a, mapped = normalize(phi(e))
    p, mx = normalize(phi(x))
    q, ix = normalize(inv(x))
    if mapped != d or mx != ix:
        raise ValueError("mirror does not carry the target or endpoint as claimed")
    t = red(v + inv(phi(u) + a))
    y = red(t + p + inv(q))
    # x = S t phi(R)^-1 t^-1 y x^-1 y^-1. Thus the product Z below
    # equals x y x y^-1, and (xy)^2 = Z y².
    z = s + [conjugate(t, phi(w)) for w in inverse_product(r)]
    # x = (xy)^5 (y^-2 Z^-1)^2 y^-1. Move y^-5 between the two
    # conjugated copies to keep their conjugators short.
    back = inverse_product(z)
    return ([red(x + y)] + [conjugate(inv(y)*2, w) for w in back]
            + [inv(y)] + [conjugate(y, w) for w in back])


def shorten(target, roots):
    """Local Hurwitz moves, adapted from burnside-infinity/j2/control/reconstruct.py.

    Also let a root cross the ends using the full product as conjugator.
    Each change strictly decreases total spelling length.
    """
    roots = list(roots)
    check_product(target, roots)
    roots = [r for r in map(red, roots) if r]
    while len(roots) > 1:
        before = sum(map(len, roots))
        i = 0
        while i + 1 < len(roots):
            a, b = roots[i:i+2]
            if a == inv(b):
                del roots[i:i+2]
                continue
            # a^5 b^5 = b^5 (b^-5 a b^5)^5 = (a^5 b a^-5)^5 a^5.
            r = conjugate(inv(b)*5, a)
            l = conjugate(a*5, b)
            if len(a) - len(r) > max(0, len(b) - len(l)):
                roots[i:i+2] = [b, r]
            elif len(l) < len(b):
                roots[i:i+2] = [l, a]
            i += 1
        if not roots:
            break
        first = conjugate(inv(target), roots[0])
        last = conjugate(target, roots[-1])
        if len(first) < len(roots[0]):
            roots = roots[1:] + [first]
        elif len(last) < len(roots[-1]):
            roots = [last] + roots[:-1]
        if sum(map(len, roots)) == before:
            break
    check_product(target, roots)
    return roots


def check_product(target, roots):
    # Independent final gate. No cyclic equivalence or finite-image test.
    stack = []
    for word in roots:
        if not word or any(c not in "abAB" for c in word):
            raise ValueError("invalid factor")
        for c in word * 5:
            if stack and c == stack[-1].swapcase():
                stack.pop()
            else:
                stack.append(c)
    if "".join(stack) != target:
        raise ValueError("literal product mismatch")


def export(target, text, *, c5=False, target_b=None):
    # Ask the normal verifier to bind and validate the same bytes first.
    command = [sys.executable, "-O", str(Path(vc.__file__)), "--c5-target" if c5 else "--target", target]
    if target_b is not None:
        command.extend(["--target-b", target_b])
    checked = subprocess.run(command, input=text, capture_output=True, text=True)
    if checked.returncode:
        raise ValueError(checked.stderr.strip())
    mode, aut, _, sections = vc.parse_stream(io.StringIO(text, newline=None))
    x = (spell(target) if c5 and set(target) <= set("1234")
         else red(vc.normalize_cli_word(target, "--target")))

    def trace(section):
        return path(x, sections[section]["cyc_turns"])

    if mode == "C5BFS":
        sec = sections["DEFAULT"]
        roots = lift_c5(x, sec["c5_start"][1], sec["c5_turns"])
    elif mode == "COLLAPSE":
        roots, _, _ = trace("DEFAULT")
    elif mode == "MIRROR":
        roots = mirror_product(x, aut, trace("PATH 1"), trace("PATH 2"))
    elif mode == "BIDIR_CONJ":
        y = red(vc.normalize_cli_word(target_b, "--target-b"))
        roots = join_product(y, trace("PATH A"), path(y, sections["PATH B"]["cyc_turns"]))
    else:
        raise ValueError("unsupported certificate mode")
    roots = [r for r in roots if r]
    check_product(x, roots)
    return x, roots


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--target", required=True, action="append")
    parser.add_argument("--target-b", action="append", help="right-hand fifth power for BIDIR_CONJ")
    parser.add_argument("--c5", action="store_true", help="use a C5BFS proof (digit targets use balanced powers)")
    parser.add_argument("--shorten", action="store_true", help="try length-decreasing factor slides")
    parser.add_argument("certificate", type=Path)
    args = parser.parse_args()
    if len(args.target) != 1:
        parser.error("supply exactly one --target")
    if args.target_b and (len(args.target_b) != 1 or args.c5):
        parser.error("supply --target-b only once and without --c5")
    try:
        x, roots = export(args.target[0], args.certificate.read_text(encoding="utf-8"),
                          c5=args.c5, target_b=args.target_b[0] if args.target_b else None)
        if not x:
            parser.error("the census text format needs a nonempty freely reduced target")
        print(x, *(shorten(x, roots) if args.shorten else roots))
    except (OSError, ValueError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
