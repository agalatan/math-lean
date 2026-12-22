"""codex-8e3d, #570. Local certificate for ADIANTURNS.md. Python 3."""

# Decorated capitals denote even positions only until binary coding.
IMAGES = dict(zip("abcABC", ("aBc", "bCa", "cAb", "CbA", "AcB", "BaC")))
CODE = dict(zip("abc", ("xy", "xyx", "xyyx")))
# Binary capitals denote inverses.
TIE = "xyxyx"
LONG = "yxxyxxyx"
TURN = {TIE: "YXYXY", LONG: "XXYXXYX"}


def check(test):
    if not test:
        raise ValueError("failed turn certificate")


def blocks(s):
    for _ in range(3):
        s = "".join(IMAGES[c] for c in s)
    return "".join(CODE[c.lower()] for c in s)


def outputs(s, need):
    """Stop immediately after emitting at least need letters in whole tiles."""
    if need <= 0:
        yield ""
        return
    check(bool(s))
    for before, after in TURN.items():
        if s.startswith(before):
            for tail in outputs(s[len(before):], need - len(after)):
                yield after + tail
    for tail in outputs(s[1:], need - 1):
        yield s[0] + tail


def cover():
    # Close adjacent pairs under substitution, including internal pairs.
    pairs = set()
    while True:
        old = pairs.copy()
        for w in set(IMAGES) | old:
            v = "".join(IMAGES[c] for c in w)
            pairs.update(v[j:j+2] for j in range(len(v)-1))
        if old == pairs:
            break
    check(len(pairs) == 12)
    for pair in pairs:
        s = blocks(pair)
        check(len(s) == 162)
        for start in range(81):
            for w in outputs(s[start:], 58):
                # The initial letter can be anywhere inside the first tile.
                for j in range(7):
                    yield w[j:j+52]


def prefixes(windows, p, m):
    return {w[:m] for w in windows if w[:m-p] == w[p:m]}


def main():
    for s, t in TURN.items():
        full = s + t[::-1].swapcase()
        check(full == full[:len(full)//5]*5)
    # The two kinds of capital run are recognizable from any four
    # contiguous capitals within one run. A centered radius three suffices.
    runs = [{w[i:i+4] for i in range(len(w)-3)} for w in TURN.values()]
    check(runs[0].isdisjoint(runs[1]))
    windows = set(cover())
    check(all(len(w) == 52 and w[0] != w[1].swapcase() for w in windows))
    print("Distinct windows in cover", len(windows))

    expected = {2: {TIE, TURN[TIE]}, 3: {LONG}}
    for p in range(1, 21):
        m = (5*p+1)//2
        hits = prefixes(windows, p, m)
        check(hits == expected.get(p, set()))
        if hits:
            print("period", p, "length", m, sorted(hits))
            check(not prefixes(windows, p, m+1))

    # A first strict increase by one after nonincreasing moves.
    plus = {1: {"xx", "yy", "XX"}, 3: {TURN[LONG], LONG[1:], LONG[:-1]}}
    for p in range(1, 23, 2):
        m = (5*p-1)//2
        hits = prefixes(windows, p, m)
        check(hits == plus.get(p, set()))
        if hits:
            print("ascent", p, m, sorted(hits))
    # The overlap and spacing assertions concern the original path.
    overlaps = {(s, t, j) for s in TURN for t in TURN
                for j in range(1, len(s)+1)
                if any(w.startswith(s) and w.startswith(t, j) for w in windows)}
    check(overlaps == {(LONG, TIE, 5)})
    check(not any(w.startswith(LONG) and w.startswith(LONG, j)
                  for w in windows for j in range(1, 12)))
    example = LONG + TIE[3:]
    # A genuine prefix, independent of the enlarged window cover.
    initial = blocks(IMAGES["a"])
    check(example in initial)
    print("Overlapping example", example, "at offset", initial.index(example))
    print("Two first choices", TURN[LONG]+TIE[3:], LONG[:5]+TURN[TIE])


if __name__ == "__main__":
    main()
