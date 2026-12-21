"""codex-8e3d · #248. Free-product checks for the two reflected lifts."""
from Cut import J2, Y1, Y2

NAMES = "tuvwx"


def inv(s):
    return s[::-1].swapcase()


def red(s):
    """Normal form in a free product of cyclic groups of order five."""
    out = []
    for c in s:
        if out and out[-1] == c.swapcase():
            out.pop()
        elif len(out) >= 2 and out[-1] == out[-2] == c:
            out[-2:] = [c.swapcase()] * 2
        else:
            out.append(c)
    return "".join(out)


def conj(s, w):
    return red(inv(w)+s+w)


def tau(s):
    return s.translate(str.maketrans("bB", "Bb"))


def state(s):
    x = z = 0
    for c in s:
        x = (x+(c == "a")-(c == "A")) % 5
        z = (z+(x+2)*((c == "b")-(c == "B"))) % 5
    return x, z


def rewrite(s):
    y = 0
    v = ""
    for c in s:
        if c in "aA":
            y = (y+(1 if c == "a" else -1)) % 5
        else:
            assert c in "bB"
            v += NAMES[y] if c == "b" else NAMES[y].upper()
    assert y == 0
    return red(v)


def sigma(s, i):
    # Literal lifts of the shear. Each use in the proof is in B.
    subst = {"a": "a"+"B"*i, "A": "b"*i+"A", "b": "b", "B": "B"}
    return red("".join(subst[c] for c in s))


def expand(s):
    out = ""
    for c in s:
        i = NAMES.index(c.lower())
        out += "a"*i + ("b" if c.islower() else "B") + "A"*i
    return red(out)


def midpoint(h, d):
    g = "aabABAB"
    assert red("".join(sigma(g, i) for i in [0, 2, 4, 1, 3])) == J2
    r = red(inv(h)+g+sigma(h, 2))
    assert rewrite(r) == "TTxxWt"
    eta = "ttxww"
    assert rewrite(sigma(r, 4)) == red(eta+eta[::-1]) == "ttxWxtt"
    assert rewrite(r+sigma(r, 2)+expand(eta)) == d


def check():
    h = "baBBabb"
    p = red(h+inv(tau(h)))
    assert inv(tau(J2)) == conj(J2, p)
    j = rewrite(conj(J2, h))
    d = "TTxxWtXWXXtxww"
    assert j == red(d+d[::-1]) == "TTxxWtXWXXtxWxtXXWXtWxxTT"
    midpoint(h, d)
    cases = (
        (Y1, "B", (3, 4), "ABA", 1, "baBBabbab", "uXvXu", "uXVV",
         "WWXTxxwxTwXXttuXvXuuXvXuuXVV"),
        (inv(Y2), "bb", (2, 1), "aaB", 0, "baBBa", "ttwUUwtt", "ttwU",
         "WWXTxxwxTwXXTwUUwTwUUwTwU"),
    )
    for y, k, goal, shortest, m, w, q, e, f in cases:
        assert state(shortest) == state(w) == goal
        t = red(k+inv(tau(k)))
        assert red(inv(tau(y))) == conj(y, t)
        choices = [n for n in range(5) if state(h+"a"*n+inv(k)) == goal]
        assert choices == [m]
        assert red(h+"a"*m+inv(k)) == w
        assert red(p+tau(w)+inv(t)+inv(w)) == ""
        assert rewrite(conj(y, k+"A"*m)) == q
        assert red(e+e[::-1]) == q
        assert red(inv(d)+q*2+e) == f
        assert red(d+f+f[::-1]+d[::-1]) == red(q*5)
        assert rewrite("Ab"*5) == "xwvut"
        assert f.startswith("WWXT")
        print(w, q, f, len(f), "shorter", "Wvu"+f[4:], len(f)-1)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check()
