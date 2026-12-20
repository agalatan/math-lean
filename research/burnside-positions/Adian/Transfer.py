"""Finite checks and prefix generator for one positive cube-free sequence.

Run python3 Transfer.py for the checks, or python3 Transfer.py 400 to
also display the first 400 letters. No imports beyond the standard library.
"""
from itertools import product, islice
from sys import argv


def require(test, detail):
    if not test:
        raise AssertionError(detail)


def cube(w):
    for p in range(1, len(w) // 3 + 1):
        for i in range(len(w) - 3*p + 1):
            if w[i:i+2*p] == w[i+p:i+3*p]:
                return i, p
    return None


def build():
    x, y = "aabab", "aabbabb"
    p, q = (x+y)*2+x, (y+x)*2+y
    require(p + q == (x+y)*5, "inverse pair")
    u, v = (s[3:-1] for s in (p*3, q*2))
    require("aab"+u+"b" == p*3 and "aab"+v+"b" == q*2, "cancellation")
    spacer = "abba"
    r, s = u + spacer, v + spacer
    w = r+s+s+r+s
    require((len(u), len(v), len(w)) == (83, 58, 360), "lengths")
    first = w + "b"
    for word in (x+y,p):
        require(first[:len(word)] == word[3:]+word[:3], "rotation")
    require(first[:1] == "a" and first[:87] == r, "prefix")
    return [w[i:]+w[:i]+c for i,c in zip((150,207,12,41),"aabb")] + [first]


def clock():
    # I.3.1–3.5, tags 0 and 1 stand for Adian's symbols 1 and 2.
    w, done = "1", 0
    while True:
        for i in w[done:]:
            yield from ((0,1), (0,1,0), (0,1,1,0))[int(i)-1]
        done = len(w)
        w = "".join(("123","231","312")[int(i)-1][::(-1)**(j%2)]
                    for j,i in enumerate(w))


def spelling():
    n = 1
    while True:
        for word in product("ab", repeat=n):
            yield from word
            for c in reversed(word):
                yield from c*4
        n += 1


def sequence():
    h = build()
    yield from h[4]
    for c,t in zip(spelling(), clock()):
        yield from h[2*(c=="b")+t]


def verify():
    h = build()
    length = 361
    require(all(len(s) == length for s in h), "uniform length")
    require(len({s[:181] for s in h}) == 5, "distinct prefixes")
    require(len({s[-181:] for s in h}) == 5, "distinct suffixes")
    for w in h[:4]:
        require(w.startswith("a"), "initial letter")
        r = w+"a"
        for p in range(1, length):
            require(r[p:] != r[:-p], ("short period", p))
    pairs = list(product(h[:4], repeat=2)) + [(h[4],h[0])]
    for x,y in pairs:
        require(cube(x+y) is None, "cube in adjacent blocks")
        for z in h[:4]:
            require(z not in (x+y)[1:-1], "unaligned image")
    require("".join(islice(sequence(), 722)) == h[4]+h[0], "initial blocks")
    print("PASS. Five 361-letter images, 68 alignment tests and 17 adjacent pairs.")


if __name__ == "__main__":
    verify()
    if len(argv) == 2:
        print("".join(islice(sequence(), int(argv[1]))))
