# research/burnside-factors/RusCentral.py
"""codex-2127. A centralizer form of the remaining four Shlepkin tests."""
from RusTrace import CAT, orbit, row, reduce
import csv
from pathlib import Path
import sys


def inverse(s):
    return s[::-1].swapcase()


def comm(u, v):
    return inverse(u) + inverse(v) + u + v


def spell(s):
    return "".join("vw"[i % 2] * int(k) for i, k in enumerate(s))


def terms(w):
    return [(x.lower(), 1 if x.islower() else -1) for x in w]


def cyclic(w):
    # Signed letters, no swap, inversion or change of powers.
    stack = []
    for mark, x in terms(w):
        if stack and mark == stack[-1][0]:
            x += stack.pop()[1]
        if x % 5:
            stack.append((mark, x % 5))
    while len(stack) > 1 and stack[0][0] == stack[-1][0]:
        mark, x = stack.pop()
        x = (x + stack[0][1]) % 5
        if x:
            stack[0] = (mark, x)
        else:
            stack.pop(0)
    return min(stack[i:] + stack[:i] for i in range(len(stack)))


def tau(w):
    return w.translate(str.maketrans("vwVW", "VWvw"))


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    with (Path(sys.argv[1]) if len(sys.argv) > 1 else CAT).open() as f:
        rows = {int(r["catalogue_id"]): r for r in csv.DictReader(f)}

    def law(i):
        r = rows[i]
        row(r)  # Check the marked spelling.
        return r["left_vw"] + inverse(r["right_vw"])

    # Start with the actual paired row.
    z = law(250)
    assert row(rows[250]) == reduce(terms(z))
    # A sequence of orbit changes and fifth-power multiplications.
    # tau commutes with powers, swaps, rotations and word inversion.
    s = row(rows[250])
    for u, root in [
        ("1212211244243433443113", "12"),
        ("1212211244412124443113", "12"),
        ("1112444121244431114343", "11"),
        ("111411111312144421113434", "1114"),
        ("11134243411134442131141114", "11"),
        ("1131244431114342424444431114", "11"),
    ]:
        assert orbit(u) == s
        assert len(root) % 2 == 0
        s = reduce(terms(spell(u) + inverse(spell(root)) * 5))

    # V is the inverse of U with both inputs inverted, up to conjugacy.
    U = "11111244421111131312144421113431"
    V = "11111244421111113431112444121313"
    assert s == orbit(U)
    assert cyclic(spell(V)) == cyclic(inverse(tau(spell(U))))

    # In the original paired letters, the test is [D1, h] = 1.
    h = "WW" + "vw" * 2 + "ww" + "vw" * 2
    assert rows[1]["right_vw"] == "www" + h[2:] + "ww"
    s = reduce(terms(comm(law(1), h)))
    assert s == reduce(terms(comm(rows[1]["left_vw"] + "WW", h)))
    for _ in range(2):
        s = reduce(terms(spell(s) + inverse(spell("11")) * 5))
    assert s == reduce(terms(spell(U) + inverse(spell(V))))
    print("Row 250 implies [D1, w^-2 (vw)^2 w^2 (vw)^2] = 1.")


if __name__ == "__main__":
    main()
