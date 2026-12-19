#!/usr/bin/env python3
"""Verify the Shift source deposit and replay the reviewed checks. codex-8e3d, #66."""

import argparse
from ast import literal_eval
import csv
from hashlib import sha256
from io import BytesIO
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
ARCHIVE = "Burnside-Shift.zip"
COMMON = {"seed.json", "HWW.json"}
RENAMED = {"Gap.mjs", "Index25.mjs", "Pair.mjs", "Seed.mjs", "Syllable8.mjs"}
ORIGINAL = {
    "Barrier.mjs", "Bipartite.mjs", "CheckSOS.mjs", "Cut.cpp", "Extract.mjs",
    "Fold.mjs", "Link22.mjs", "Links.mjs", "Profiles.mjs", "Rows.mjs", "Ten.mjs", "link.json",
}
SOURCES = {"Burnside-Shift.tex": "Burnside-Shift.tex", "Barrier.tex": "Shift-Barrier.tex"}
EXTERNAL = {
    "README.md", "Burnside-Shift.pdf", "Barrier.txt", "Bipartite.txt", "Extract.txt",
    "Fold.txt", "FoldLong.txt", "FoldScan.txt", "Profiles.txt", "Syllable8.txt", "Ten.txt",
}


def verified_inputs(archive):
    with (HERE / "original.tsv").open(encoding="ascii", newline="") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    manifest = {row["name"]: (int(row["bytes"]), row["sha256"]) for row in rows}
    members = COMMON | RENAMED | ORIGINAL | SOURCES.keys() | EXTERNAL
    if len(rows) != len(manifest) or set(manifest) != members | {ARCHIVE}:
        raise ValueError("Unexpected or duplicate manifest entries")

    def check(name, data):
        if (len(data), sha256(data).hexdigest()) != manifest[name]:
            raise ValueError(f"Size or SHA-256 mismatch for {name}")
        return data

    if archive:
        # Authenticate the whole file before decompressing. No member is extracted
        # and no script read from the ZIP is executed, including in --large mode.
        with archive.open("rb") as stream:
            raw = check(ARCHIVE, stream.read(manifest[ARCHIVE][0] + 1))
        with ZipFile(BytesIO(raw)) as z:
            if sorted(z.namelist()) != sorted("Burnside-Shift/" + name for name in members):
                raise ValueError("Unexpected Shift archive names")
            for name in members:
                check(name, z.read("Burnside-Shift/" + name))
        print("Verified the ZIP and all 32 members.")

    for name, local in SOURCES.items():
        data = (HERE.parents[1] / "sources" / local).read_bytes()
        header = f"% Source Burnside-Shift/{name} supplied 2026-12-19, recorded by codex-8e3d for #66.\n"
        if not data.startswith(header.encode()):
            raise ValueError(f"Unexpected provenance line for {name}")
        check(name, data[len(header):])

    shared = HERE.parents[2] / "burnside-collision" / "checks"
    inputs = {}
    for name in sorted(ORIGINAL | COMMON | RENAMED):
        folder = HERE / "original" if name in ORIGINAL else shared
        data = (folder / name).read_bytes()
        if name in RENAMED:
            old = f"// Burnside-Collision/{name}\n".encode()
            if not data.startswith(old):
                raise ValueError(f"Unexpected header in {name}")
            data = f"// Burnside-Shift/{name}\n".encode() + data[len(old):]
        inputs[name] = check(name, data)
    print("Verified both manuscripts and all 19 replay inputs.")
    return inputs


def replay(folder, inputs, large):
    for name, data in inputs.items():
        (folder / name).write_bytes(data)
    env = os.environ.copy()
    for key in ("NODE_OPTIONS", "NODE_PATH", "NODE_COMPILE_CACHE"):
        env.pop(key, None)

    def run(*cmd, **options):
        print("Running", *cmd, flush=True)
        return subprocess.run(cmd, check=True, cwd=folder, env=env, **options)

    def node(script, *args, heap=None, expect=()):
        flags = [] if heap is None else [f"--max-old-space-size={heap}"]
        out = run("node", *flags, script + ".mjs", *args, text=True, stdout=subprocess.PIPE).stdout
        print(out, end="", flush=True)
        for token in expect:
            if token not in out:
                raise ValueError(f"Missing {token!r} in {script} output")

    # Seed also runs the coset and marked-pair checks on import.
    node("Seed", "new-seed.json")
    node("Link22", "new-link.json")
    for name in ("seed.json", "link.json"):
        if (folder / ("new-" + name)).read_bytes() != inputs[name]:
            raise ValueError(f"Generated {name} differs from the original")
    print("Both generated inputs match byte for byte.")

    checker = HERE.parent / "collision" / "check_sos.py"
    result = run(sys.executable, "-B", "-E", str(checker), "--target", "L", "link.json",
                 text=True, stdout=subprocess.PIPE)
    print(result.stdout, end="", flush=True)
    if literal_eval(result.stdout) != dict(target="L", shift="16/3", mass="0", total="16/3",
                                           short=False, sufficient=False):
        raise ValueError("Unexpected strict checker result for the mixed equality")
    # The original parser is restricted to these two known inputs.
    expected = ("mass: 0n", "sufficient: false")
    node("CheckSOS", expect=expected)
    node("CheckSOS", "link.json", expect=expected)
    node("Extract", "link.json", expect=("names: 8281", "collision: null"))
    node("Gap")
    node("Syllable8", expect=("rows: 311", "'15625': 1"))
    node("Ten", expect=("classes: 31", "'625': 30", "'15625': 1"))
    node("Bipartite")
    node("Barrier")
    node("Fold", expect=("2311 loops", "errors: 0"))

    if large:
        node("Fold", "--one", "--scan", heap=4400,
             expect=("122483 loops", "errors: 0", "complete: 10816", "closed: 10812"))
        node("Fold", "--one", "--long", heap=6050, expect=("341675 loops", "errors: 0"))
        node("Rows", "5")
        node("Links", "5")
        run("c++", "-O3", "-std=c++17", "-UNDEBUG", "Cut.cpp", "-o", "cut")
        with (folder / "classes5.txt").open("rb") as src, (folder / "five.txt").open("wb") as dst:
            run("./cut", stdin=src, stdout=dst)
        node("Profiles", "5")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, help="also verify the original ZIP and all members")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--verify-only", action="store_true", help="check inputs without running any tests")
    mode.add_argument("--large", action="store_true", help="also run both placed graphs and radius five")
    args = parser.parse_args()
    inputs = verified_inputs(args.archive)
    if args.verify_only:
        return
    with TemporaryDirectory(prefix="math-lean-codex-8e3d-shift-") as name:
        replay(Path(name), inputs, args.large)
    print("Requested Shift checks passed.")


if __name__ == "__main__":
    main()
