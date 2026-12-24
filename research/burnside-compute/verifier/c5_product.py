"""Lift a P+A path out of C5*C5, retaining every free-group correction.

codex-8e3d, #837. Inputs are validated by verify_cert before conversion.
"""
import verify_cert as vc
from verify_cert import free_red as red, inv_word as inv


def power(letter, e):
    """Balanced spelling of a generator power modulo five."""
    n = (e + 2) % 5 - 2
    return letter * n if n >= 0 else letter.swapcase() * (-n)


def spell(digits):
    return "".join(power("ab"[i % 2], int(d)) for i, d in enumerate(digits))


def corrections(word):
    """Extract conjugates of a^5 and b^5 from a word trivial in C5*C5."""
    stack, roots = [], []
    for c in word:
        if stack and stack[-1] == c.swapcase():
            stack.pop()
        elif len(stack) >= 2 and stack[-2] == stack[-1] == c:
            # h c³ = (h c h^-1)^5 h c^-2
            del stack[-2:]
            prefix = "".join(stack)
            roots.append(prefix + c + inv(prefix))
            stack.extend(c.swapcase() * 2)
        else:
            stack.append(c)
    if stack:
        raise ValueError("unaccounted free-product difference")
    return roots


def transport(w, src, roots, images, prefix="", invert=False):
    """Given a product for src, obtain one for w by a substitution,
    optional inversion and conjugation, then correct the difference in F.
    """
    sub = str.maketrans({"a": images[0], "b": images[1], "A": inv(images[0]), "B": inv(images[1])})

    def lift(u):
        return red(prefix + (inv(u) if invert else u).translate(sub) + inv(prefix))

    extra = corrections(w + inv(lift(src)))
    return extra + [lift(r) for r in (reversed(roots) if invert else roots)]


def uncanon(w, digits, roots):
    # Find the lift of the canonical key by matching every rotation in
    # either orientation. Its first two exponents are normalized to 1.
    v = []
    for c in w:
        vc.c5_lin_push(v, "ab".index(c.lower()), 1 if c.islower() else -1)
    h = ""
    while len(v) > 1 and v[0][0] == v[-1][0]:
        g, e = v.pop()
        h += power("ab"[g], -e)
        rem = (e + v[0][1]) % 5
        if rem:
            v[0] = (g, rem)
        else:
            v.pop(0)
    if not v and not digits:
        return corrections(w) + roots
    if len(v) != len(digits) or len(v) < 2:
        raise ValueError("unexpected syllable count")
    for inverted in (False, True):
        seq = [(g, -e) for g, e in reversed(v)] if inverted else v
        for offset in range(len(seq)):
            rot = seq[offset:] + seq[:offset]
            if all((e - int(digits[j]) * rot[j % 2][1]) % 5 == 0 for j, (_, e) in enumerate(rot)):
                prefix = h + "".join(power("ab"[g], e) for g, e in seq[:offset])
                images = [power("ab"[g], e) for g, e in rot[:2]]
                return transport(w, spell(digits), roots, images, prefix, inverted)
    raise ValueError("no inverse for the canonicalization")


def lift_c5(target, start, turns):
    """Undo moves from the empty key to the original target."""
    # A verified path may revisit a key. Dropping such loops avoids
    # unnecessary, potentially exponential, repeated inverse substitutions.
    last = {step[-1]: i for i, step in enumerate(turns)}
    key, path = start, []
    while key:
        step = turns[last.get(key, -1) + 1]
        path.append(step)
        key = step[-1]
    turns = path
    roots = []
    current = ""
    for i in reversed(range(len(turns))):
        step = turns[i]
        before = turns[i-1][-1] if i else start
        if step[0] == "P":
            _, _, offset, root, *_ = step
            h = spell(before[:offset])
            # An odd syllable cut starts at b, even though digit keys start at a.
            raw = root * 5 + spell(before)[len(h):] + h
            moved = [inv(root)] + uncanon(raw, current, roots)
            roots = [red(h + r + inv(h)) for r in moved]
        else:
            _, _, g, pre, b, balanced, *_ = step
            x, y = "ab"[g], "ab"[1-g]
            block = x + power(y, b)
            parts = []
            for j, ch in enumerate(before):
                if j % 2 != g:
                    parts.append(power(y, int(ch)))
                else:
                    n = pre * int(ch) % 5
                    parts.append(inv(block) * (5-n) if balanced and n > 2 else block * n)
            raw = "".join(parts)
            # Undo x -> (x y^b)^pre by x -> x^(1/pre) y^(-b).
            # The discrepancy now consists entirely of generator fifths.
            images = list("ab")
            images[g] = power(x, pow(pre, -1, 5)) + power(y, -b)
            roots = transport(spell(before), raw, uncanon(raw, current, roots), images)
        current = before
    return uncanon(target, start, roots)
