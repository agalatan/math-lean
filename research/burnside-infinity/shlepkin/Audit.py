"""Audit the data and emit the two small inputs used by the checkers in a scratch directory."""
import csv
import re
from collections import Counter
from pathlib import Path

assert __debug__
root = Path(__file__).resolve().parent
named = dict(
    J1="aabAABaBBabAbbABababABABaBabAbABabbabABBAB",
    J2="aabABABaBBabAbABababABBABaBabAABabbabAbbAB",
    F1="BAbABaabAABaabABAbaBabABAbaaBAAbaaBAbABaba",
    F2="aBabABAAbAABAAbABabaBAbABabaaBaabaaBabABAb",
    D52="AABBAbabaBAABBAbabaabbabaababbaBABAbaababbabaabbabaB",
    D44="abaaBaabaBAAbaBaabaaBabaaBAbABAbaaBAbABAbaaB",
)


def reduce_word(word):
    out = []
    for c in word:
        if out and out[-1] == c.swapcase():
            out.pop()
        elif out[-2:] == [c, c]:
            out[-2:] = [c.swapcase()] * 2
        else:
            out.append(c)
    return "".join(out)


def table(filename, separator=","):
    with (root / filename).open() as f:
        return list(csv.DictReader(f, delimiter=separator))


def sub(word, v, w):
    return "".join({"v": v, "w": w}[c] for c in word)


def signed(left, right):
    return left + right[::-1].swapcase()


rows = table("Shlepkin-89.csv")
assert len(rows) == len({r["catalogue_id"] for r in rows}) == 89
assert Counter(int(r["letters_per_side"]) for r in rows) == {30: 2, 32: 16, 34: 23, 36: 48}
theorems = {}
for module, prefix in [("Shlepkin", "free_row"), ("Catalogue", "criterion")]:
    pattern = r"theorem " + prefix + r'(\d+) : Finite Free.B ↔\s+holds Free.x Free.y "([01]+)" "([01]+)"'
    lean = (root / "lean" / (module + ".lean")).read_text()
    for k, left, right in re.findall(pattern, lean):
        assert k not in theorems
        theorems[k] = (prefix + k, left, right)
assert len(theorems) == 30
assert named["J2"] in (root.parent / "j2/lean/FiveCommutators.lean").read_text()
results = table("width/Results.csv")
assert len(results) == 89
algebra = {r["id"]: r for r in table("algebra/audit.tsv", "\t")}
words = {}
bits = str.maketrans("ab", "01")
for row, bound in zip(rows, results):
    k = row["catalogue_id"]
    left, right = row["left_ab"], row["right_ab"]
    v, w = row["left_vw"], row["right_vw"]
    assert sub(v, "ab", "ba") == left and sub(w, "ab", "ba") == right
    assert len(left) == len(right) == int(row["letters_per_side"])
    words[k] = signed(left, right)
    assert words[k] == row["signed_relator"]
    changed = reduce_word(signed(sub(v, "a", "baB"), sub(w, "a", "baB")))
    assert changed == row["changed_generators_relator"] and len(changed) == int(row["changed_length"])
    if k == "1":
        assert changed == named["D44"]
    theorem = row["lean_finiteness_criterion"]
    if theorem:
        assert theorems[k] == (theorem, left.translate(bits), right.translate(bits))
    assert bool(theorem) == (k in theorems) == bool(int(bound["criterion"]))
    assert (k, left, right) == (bound["id"], bound["left"], bound["right"])
    assert row["first_nonzero_degree_mod_I5"] == algebra[k]["mod5"]
    assert algebra[k]["mod6"] == "0" and bound["degree_mod5"] == algebra[k]["raw"]
# D52 is an alternate test for row 1. Each step replaces a cube by an inverse square.
short = words["1"]
for offset in (12, 16, 10, 10):
    short = short[offset:] + short[:offset]
    assert short.startswith(short[:2] * 3)
    short = short[:2][::-1].swapcase() * 2 + short[6:]
assert short[37:] + short[:37] == named["D52"]
assert set(theorems) <= set(words)
for subset, d9, d12 in [(results, [32,8,8,16,21,4], [30,59]),
                         ([r for r in results if r["id"] in theorems], [1,1,4,6,14,4], [3,27])]:
    assert Counter(int(r["test9"]) for r in subset) == dict(enumerate(d9, 1))
    assert Counter(int(r["lower_bound"]) for r in subset) == dict(enumerate(d12, 12))
assert sorted(int(r["id"]) for r in results if r["id"] in theorems and r["lower_bound"] == "12") == [1845,1906,2035]

fields = ("catalogue_id table_1_page left_ab right_ab representative_catalogue_id "
          "lean_finiteness_criterion first_nonzero_degree_mod_I5").split()
with open("Catalogue.csv", "w", newline="") as out:
    writer = csv.DictWriter(out, fields, extrasaction="ignore", lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
with open("words.txt", "w") as out:
    for label, word in (words | named).items():
        print(label, word, file=out)
print("89 rows, 30 Lean theorem statements and two width distributions checked")
