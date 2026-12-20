"""Replay stored witnesses and check that all sections use matching words."""
import argparse
import csv
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
POS = ROOT / "positive"
PY = [sys.executable, "-B"]


def run(folder, command, expected=None):
    dest = ROOT / folder
    print(f"\nChecking {folder} / {' '.join(command[1:])}", flush=True)
    env = dict(os.environ, PYTHONPATH=str(POS / "Checks"), PYTHONDONTWRITEBYTECODE="1")
    result = subprocess.run(command, cwd=dest, env=env, check=True, text=True,
                            stdout=subprocess.PIPE if expected else None)
    if expected and result.stdout != (dest / expected).read_text():
        raise ValueError(f"{folder}/{expected} disagrees with the replay")


def strings(path):
    return dict(re.findall(r'^def (\w+)(?: : String)? := "([A-Za-z]+)"', path.read_text(), re.M))


def check_spelling():
    with (ROOT / "shlepkin/Shlepkin-89.csv").open(newline="") as f:
        rows = list(csv.DictReader(f))
    assert len(rows) == 89 and rows[0]["catalogue_id"] == "1"
    words = strings(POS / "Formal/Sixty.lean")
    assert words["L"] == rows[0]["left_ab"] and words["R"] == rows[0]["right_ab"]
    assert words["R"] + words["T"] == words["block"] * 5
    output = (POS / "Checks55/Check60.expected").read_text().splitlines()
    assert output[1:3] == [words["first"], words["second"]]
    pair = strings(POS / "Lean/Positive.lean")
    core = ROOT.parent / "burnside-5/Burnside5/Core/SecondFortyTwo.lean"
    assert pair["old"] == strings(core)["letters"]
    single = strings(POS / "Formal/Single.lean")
    short = strings(POS / "Formal/Thin.lean")
    assert all(short[k] == pair[k] for k in ("left", "right"))
    assert all(short[k] == single[k] for k in ("suffix41", "single75"))
    assert pair["left"] + single["suffix41"] == single["single75"]
    assert [len(pair["left"]), len(pair["right"]), len(single["single75"])] == [34, 29, 75]
    assert single["single75"] == output[4].split()[2]
    print("The 42-, 60- and 75-letter spellings agree across the catalogue and Lean sources.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--width", action="store_true", help="repeat J2 and 89-row width checks")
    args = parser.parse_args()
    if not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
        parser.error("Enable assertions, including in child processes")
    check_spelling()
    for module in ("row", "commutator", "first42"):
        run("routes", [*PY, f"{module}.py"])
    run("j2", [*PY, "verify.py", "--node"] + (["--width"] if args.width else []))
    run("shlepkin", [*PY, "index.py"])
    run("shlepkin", ["bash", "check.sh", "quick"])
    if args.width:
        run("shlepkin", ["bash", "check.sh", "width"])
    run("positive/Checks", [*PY, "replay.py"])
    run("positive/Checks", [*PY, "fiber.py"])
    for module in ("Four", "Context", "Check60"):
        run("positive/Checks55", [*PY, f"{module}.py"], f"{module}.expected")
    run("positive/Checks55", [*PY, "Weights.py"])
    run("positive/Formal", [*PY, "Catalogue.py"])
    run("positive/Second", [*PY, "Verify.py", "hit20"], "Verify.expected")
    run("positive/Second/Audit", [*PY, "verify.py"])
    print("\nSelected checks passed. See the guides for exhaustiveness and Lean runs.")


if __name__ == "__main__":
    main()
