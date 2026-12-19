"""Read the pinned certificates and the draft's Lean literals. codex-8e3d."""

import csv
import gzip
import hashlib
import json
import re
from pathlib import Path
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parents[1]
PRODUCT = PROJECT / "data/directions/Product-13-24.json"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def read_data(directory, name):
    """Read only one named member. Check the same bytes across all containers."""
    with (HERE / "inputs.tsv").open(encoding="utf-8") as f:
        record, = (r for r in csv.DictReader(f, delimiter="\t")
                   if Path(r["member"]).name == name)
    expected = int(record["bytes"])
    plain, gz = directory / name, directory / (name + ".gz")
    if plain.exists():
        require(plain.stat().st_size == expected, f"Bad input size for {name}")
        data = plain.read_bytes()
    elif gz.exists():
        with gzip.open(gz, "rb") as f:
            data = f.read(expected + 1)
    else:
        with ZipFile(directory / record["archive"]) as z:
            info = z.getinfo(record["member"])
            require(info.file_size == expected, f"Bad archive size for {name}")
            data = z.read(info)
    require(len(data) == expected and hashlib.sha256(data).hexdigest() == record["sha256"],
            f"Wrong certificate for {name}")
    return data


def literals():
    lean = PROJECT / "Burnside5/Transport"
    roots = (lean / "WidthBound.lean").read_text().split("def roots : List String :=")[1]
    roots = json.loads(roots.split("theorem roots_length")[0])
    target = re.search(r'def letters100 :=\s*"([xyXY]+)"',
                       (lean / "Adjusted.lean").read_text()).group(1)
    require(len(roots) == len(set(roots)) == 31 and len(target) == 100
            and all(re.fullmatch(r"[xyXY]{1,6}", w) for w in roots),
            "Unexpected Lean literals")
    return roots, target
