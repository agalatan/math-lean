"""Join the two result sets by the printed IDs and link the Lean declarations."""
from collections import Counter
import csv
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent


def read(name, key):
    with (HERE / name).open(newline="") as f:
        rows = list(csv.DictReader(f))
    result = {row[key]: row for row in rows}
    assert len(result) == len(rows) == 89
    return result


def render():
    data = read("Shlepkin-89.csv", "catalogue_id")
    widths = read("width/Results.csv", "id")
    assert data.keys() == widths.keys()
    defs = {}
    for path in sorted((HERE / "lean").glob("*.lean")):
        for i, line in enumerate(path.read_text().splitlines(), 1):
            m = re.match(r"^theorem (criterion\d+|free_row\d+)\b", line)
            if m:
                assert m[1] not in defs
                defs[m[1]] = f"lean/{path.name}#L{i}"
    counts = Counter()
    items = []
    for key, row in data.items():
        w = widths[key]
        assert (w["left"], w["right"]) == (row["left_ab"], row["right_ab"])
        th = row["lean_finiteness_criterion"]
        assert bool(th) == bool(int(w["criterion"]))
        rep = row["representative_catalogue_id"]
        lb = int(w["lower_bound"])
        assert rep in data and lb in (12, 13)
        assert not (th and rep == "1")
        group = "Criterion" if th else ("Row 1 class" if rep == "1" else "Other")
        counts[group, lb] += 1
        link = f"[`{th}`]({defs[th]})" if th else "—"
        items.append(f"| {key} | {row['letters_per_side']} | {row['changed_length']} | "
                     f"{rep} | {lb} | {link} |")
    assert len(items) == 89 and len(set(k[0] for k in counts)) == 3
    lines = [
        "# The 89 equations by printed identifier", "",
        "[Catalogue and words](Shlepkin-89.csv) · [Width data](width/Results.csv) · "
        "[Proof of the bounds](width/Proof.md) · [Interpretation](README.md)", "",
        "**All 89 original words require at least 13 fifth powers** by the",
        "[six-pair exclusion](width/Pairs.md) together with the first stage.",
        "The tables below show the first stage alone so the remaining 30 cases",
        "can be identified for replay. The three sets below are disjoint.",
        "Width is a **lower bound** on the",
        "number of unrestricted fifth powers for the original signed word.",
        "It need not be attained or carry over to the changed spelling.", "",
        "| Set | First stage 12 | First stage 13 | Total |", "|---|---:|---:|---:|",
    ]
    for name in ("Criterion", "Row 1 class", "Other"):
        a, b = counts[name, 12], counts[name, 13]
        lines.append(f"| {name} | {a} | {b} | {a+b} |")
    lines.extend(["", "Side counts letters in either original side. Changed counts signed letters",
                  "in the transformed relator. Class is the smallest printed identifier",
                  "in the bounded search component. A theorem link proves equivalence",
                  "with finiteness on the free generators. A dash records no such claim.",
                  "", "| ID | Side | Changed | Class | First stage | Lean criterion |",
                  "|---:|---:|---:|---:|---:|---|", *items, "",
                  "Regenerate with `python3 -B index.py --write` in this directory."])
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    target = HERE / "Index.md"
    content = render()
    if sys.argv[1:] == ["--write"]:
        target.write_text(content)
    if target.read_text() != content:
        raise ValueError("Regenerate shlepkin/Index.md and inspect the change")
    print("All 89 rows match their width data and theorem links.")
