"""codex-2f29. Replay the three comparisons and check the joined per-row table."""
import argparse
import csv
import io
import subprocess
import sys
import tempfile
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
CAT = HERE.parent / "shlepkin"


def read_rows(path, key):
    with path.open(newline="") as src:
        items = list(csv.DictReader(src))
    rows = {r[key]: r for r in items}
    assert len(items) == len(rows) == 89
    return rows


def inv(word):
    return word[::-1].swapcase()


def controls():
    words = {}
    for line in (HERE.parent / "j2/README.md").read_text().splitlines():
        if line.startswith(("J1 ", "J2 ", "F2 ")):
            name, word = line.split()
            assert name not in words and len(word) == 42
            words[name] = word
    assert set(words) == {"J1", "J2", "F2"}
    # StarSlopes §1. Keep this literal lift, including its b powers.
    c = "Aba"
    v = [inv(c)*i + "B"*i + "abA" + ("b"*(i-1) if i else "B") + c*(i+1)
         for i in range(5)]

    def u(i, j):
        return v[0]*i + v[j] + inv(v[0])*i

    words["delta"] = (inv(u(4, 1)) + u(0, 3) + inv(u(1, 2)) + u(3, 2)
                      + u(0, 2) + inv(u(0, 3)) + u(0, 1) + inv(u(4, 2)))
    return words


def checked_node(name, cols):
    result = subprocess.check_output(["node", name, "--rows"], text=True, cwd=HERE)
    rows = {}
    for line in result.splitlines():
        key, *data = line.split()
        assert key not in rows and len(data) == cols
        rows[key] = data
    return rows


def directions(words):
    masks = {s for s in range(64) if s.bit_count() >= 4}
    payload = "".join(f"{key} {word}\n" for key, word in words.items())
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "directions"
        subprocess.run(["c++", "-std=c++17", "-O3", "-Wall", "-Wextra", "-Werror",
                        "-isystem", "../../burnside-star/code", "Directions.cpp", "-o", exe],
                       cwd=HERE, check=True)
        output = subprocess.check_output([exe], input=payload, text=True)
    table = {key: {} for key in words}
    for line in output.splitlines():
        s, key, d = line.split()
        s, d = int(s), int(d)
        assert s not in table[key]
        table[key][s] = d
        if s.bit_count() >= 5:
            assert d == 0
        else:
            assert 6 <= d <= 12
            if key in {"J1", "J2", "delta"}:
                assert d == (7 if s & 32 else 6)
            if key == "F2":
                assert d == (10 if s & 1 else 6)
    assert all(row.keys() == masks for row in table.values())
    return table


def compare():
    # Cross-check the 30 flags and original words against the Lean statements.
    with tempfile.TemporaryDirectory() as tmp:
        subprocess.run([sys.executable, "-B", CAT / "Audit.py"], cwd=tmp, check=True)
    catalogue = read_rows(CAT / "Shlepkin-89.csv", "catalogue_id")
    widths = read_rows(CAT / "width/Results.csv", "id")
    pairs = checked_node("Pairs.mjs", 1)
    transfer = checked_node("Transport.mjs", 5)
    assert catalogue.keys() == widths.keys() == pairs.keys() == transfer.keys()
    words = controls()
    for key, r in catalogue.items():
        w = widths[key]
        assert key.isdecimal()
        assert (r["left_ab"], r["right_ab"]) == (w["left"], w["right"])
        assert r["signed_relator"] == w["left"] + inv(w["right"])
        assert int(w["criterion"]) == bool(r["lean_finiteness_criterion"])
        words[key] = r["signed_relator"]
    table = directions(words)
    out = io.StringIO()
    writer = csv.writer(out, lineterminator="\n")
    writer.writerow("id criterion component width_lower paired_layer7 diagonal_out diagonal_in m n u w e".split())
    expected = {"1213": 11, "1221": 10, "1234": 10, "1242": 10, "0111": 10, "0000": 12}
    counts, marked, first = Counter(), Counter(), Counter()
    for key in sorted(catalogue, key=int):
        r, w = catalogue[key], widths[key]
        component = r["representative_catalogue_id"]
        line, = pairs[key]
        # Check each of the 15 choices, including the missing-diagonal comparison
        # against independent raw Magnus data from the earlier width calculation.
        a, b = int(w["degree_mod5"]), expected[line]
        for s, d in table[key].items():
            if s.bit_count() == 4:
                assert d == (b if s & 2 else a), (key, s, d)
        counts[b] += 1
        if w["criterion"] == "1":
            marked[b] += 1
        if component == "1":
            first[b] += 1
        writer.writerow([key, w["criterion"], component, w["lower_bound"], line, a, b, *transfer[key]])
    assert counts == {10: 38, 11: 47, 12: 4} and marked == {10: 30} and first == {11: 30}
    for key, line, coordinates in [("27", "1242", "00244"), ("1906", "1221", "43134")]:
        assert pairs[key] == [line] and "".join(transfer[key]) == coordinates
        assert widths[key]["criterion"] == "1"
    print("All 22 masks checked for 89 rows and J1, J2, F2, delta.")
    print("Diagonal admitted, four directions. Counts by first degree", dict(sorted(counts.items())))
    return out.getvalue()


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate Rows.csv")
    args = parser.parse_args()
    path = HERE / "Rows.csv"
    data = compare().encode()
    if args.write:
        path.write_bytes(data)
    assert path.read_bytes() == data
    print("Rows.csv verified.")
