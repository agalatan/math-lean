#!/usr/bin/env python3
"""Replay literal free products, optionally matching the archives. codex-8e3d."""
import argparse
import csv
import gzip
import re
from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parents[1]
# Lines-Checks.zip, Companion.txt. Use the same small witness without
# requiring another checkout or any of the archived binaries.
COMPANION = """abAbAbabAbaabAbAbabababAAABaBABaBaBAABaBBaBBaBAA
abAbAbabAbaabAbAbabababABABABABaBaBAABaBABaBaBA
abAbAbabAbaabAbAbaaBaBAABaBABaBaBA
abAA
aaBaBAA
aabAbbAbbAbbAbaaBaBBaBBaBAA
aabAbbAbbAbABaBBaBBaBAA
aabAbbAbbAbaaaBaBAABaBAbAbaabAbAAABaBBaBBaBAA
aabAbbAbbAbaaaBAABaBBaBBaBAA
aabAbbAbbAbaabAbAbABaBaBAABaBBaBBaBAA
aabAbbAbbAbaabAbAbaaBABaBaBAABaBBaBBaBAA
"""
RAW_SHA = "629ccf714bc93f2ca11d7438ce02d002d856173aa41000ee6573816cfebf2c88"
PREFIX_SHA = "8bd3c983acadfc93c12010787cec4d621df1fe6d186210b4dd02bab3cd46cdf6"
TRUE_SHA = "5b3187448834e074a906d3b2045df80302cfba616ed1d6283a0c13a031b91186"


def require(ok, label):
    if not ok:
        raise ValueError(label)


def inverse(word):
    return word[::-1].swapcase()


def reduce_word(word):
    stack = []
    for c in word:
        require(c in "abAB", "invalid letter")
        if stack and stack[-1] == c.swapcase():
            stack.pop()
        else:
            stack.append(c)
    return "".join(stack)


def check(target, roots):
    require(target and roots and target == reduce_word("".join(w * 5 for w in roots)), target)


def pentagon(t, m):
    # Burnside-Pentagon.tex. Short representatives apply only to the
    # prescribed b-powers in the target, never in the proof of equality.
    def b(n):
        return ("", "b", "bb", "BB", "B")[n % 5]

    word = reduce_word("".join(
        "abA" + b(j) + "A" + b(-t) + "a" + b(m-t-j)
        for j in ((1+t)*i for i in range(5))))
    while word and word[0] == word[-1].swapcase():
        word = word[1:-1]
    return word


def companion():
    # Lines-Checks.zip, Word.mjs. Expand the two shear substitutions.
    def beta(word, a):
        subst = {"a": a, "A": inverse(a), "b": "b", "B": "B"}
        return "".join(subst[c] for c in word)

    l2, l3, l4 = "ABaB", "aabAbA", "abA"
    g = l3 + beta(l2+l2+inverse(l4), "aB")
    h = "B" + beta(l2+inverse(l3), "aB") + inverse(l4)
    return reduce_word(beta(inverse(g)+inverse(h)+g, "ab") + h)


def read_lean(name):
    text = (PROJECT / "Burnside5" / "Tools" / f"{name}.lean").read_text(encoding="utf-8")
    target = re.search(r"^def target : Word := \[([abAB,]+)\]$", text, re.M)[1]
    rows = re.search(r"^def roots : List Word := \[([\[\]abAB,\s]+)\]$", text, re.M)[1]
    require(re.fullmatch(r"\s*\[[aAbB,]+\](?:,\s*\[[aAbB,]+\])*\s*", rows), name)
    roots = [r.replace(",", "") for r in re.findall(r"\[([aAbB,]+)\]", rows)]
    return target.replace(",", ""), roots


def read_products():
    products = (PROJECT / "data" / "Products.txt").read_bytes()
    require(sha256(products).hexdigest() ==
            "95eea94ca2638b5cbeee2c489faaecdd7048955f027af2c13db7e3ef5dccbd02",
            "Products.txt digest")
    targets = set()
    for line in products.decode("ascii").splitlines():
        target, *roots = line.split()
        check(target, roots)
        require(target not in targets and 25 <= len(target) <= 42, target)
        require(len(target) == 42 or len(roots) + 12 <= len(target), target)
        targets.add(target)
    require(len(targets) == 192, "short product count")

    tex = (PROJECT / "sources" / "Burnside-Descent.tex").read_text(encoding="utf-8")
    old = dict(re.findall(r"^ (E_[+-]|J_[12])&\\texttt\{([aAbB]{42})\}", tex, re.M))
    require(len(old) == 4, "exceptional words")
    terminal = targets.union(old.values())
    require(len(terminal) == 196, "terminal count")
    result = "".join(f"{len(w)} {w}\n" for w in sorted(terminal, key=lambda w: (len(w), w)))
    require(sha256(result.encode("ascii")).hexdigest() == TRUE_SHA, "true34")
    print("Descent: 192 products. Adding four historical exceptions recovers true34.")

    for m, label in [(4, "J_1"), (3, "J_2")]:
        w = pentagon(1, m)
        require(len(w) == 42 and old[label] in w+w, label)

    j1 = {}
    for name, file, count, size in [("J1", "J1.txt", 23, 522), ("J1Ten", "J1-ten.txt", 25, 524)]:
        target, roots = read_lean(name)
        require(target == old["J_1"] and (len(roots), sum(map(len, roots))) == (count, size), name)
        check(target, roots)
        j1[file] = roots
    print("J1: both certificates pass (23 and 25 roots), leaving E+, E- and J2.")

    pent = (HERE / "PentagonRoots.txt").read_bytes()
    lines = pent.decode("ascii").splitlines()
    require(len(lines) == 2, "pentagon rows")
    for line, m, count in zip(lines, [2, 4], [66, 200]):
        target, *roots = line.split()
        require(len(target) == 47 and target == pentagon(2, m) and len(roots) == count, target)
        check(target, roots)
    print("Pentagon: 66 and 200 roots for the 47-letter targets (2,2) and (2,4).")

    target, *roots = COMPANION.split()
    require(target == companion() and len(target) == 48 and len(roots) == 10, "companion")
    check(target, roots)
    print("Lines: ten roots for the 48-letter companion.")
    return products, result, j1, pent


def stream_check(raw, prefix, terminal):
    require(sha256(raw).hexdigest() == RAW_SHA, "candidate stream digest")
    lines = raw.splitlines()
    require(len(lines) == 199633 and all(re.fullmatch(rb"[aAbB]{25,42}", x) for x in lines),
            "candidate stream")
    require(sha256(prefix).hexdigest() == PREFIX_SHA and len(prefix.splitlines()) == 1101,
            "prefix22")
    require(sha256(terminal).hexdigest() == TRUE_SHA, "true34")


def archives(path, products, result, j1, pent):
    with (PROJECT / "data" / "archives.tsv").open(encoding="ascii", newline="") as src:
        rows = list(csv.DictReader(src, delimiter="\t"))
    require(len(rows) == len({row["archive"] for row in rows}) == 33, "archive manifest")
    for row in rows:
        name = row["archive"]
        require(Path(name).name == name and name.endswith(".zip"), name)
        data = (path / name).read_bytes()
        require(len(data) == int(row["bytes"]) and sha256(data).hexdigest() == row["sha256"], name)
    with ZipFile(path / "Descent-Checks.zip") as z:
        require(z.read("Products.txt") == products and z.read("true34").decode("ascii") == result,
                "Descent originals")
        stream_check(gzip.decompress(z.read("raw.gz")), z.read("prefix22"), z.read("true34"))
    with ZipFile(path / "Pentagon-Checks.zip") as z:
        for name, roots in j1.items():
            require(z.read(name).decode("ascii").split() == roots, name)
        require(z.read("PentagonRoots.txt") == pent, "PentagonRoots.txt")
    with ZipFile(path / "Lines-Checks.zip") as z:
        require(z.read("Companion.txt").decode("ascii") == COMPANION, "Companion.txt")
    print("Matched 33 archives, the product inputs and the saved stream (199633 → 1101 → 196).")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archives", type=Path, help="directory with the 33 ZIP files in archives.tsv")
    args = parser.parse_args()
    inputs = read_products()
    if args.archives:
        archives(args.archives, *inputs)
