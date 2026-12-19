#!/usr/bin/env python3
"""Check the Mixed deposit and replay the supplied computations. codex-8e3d, #70."""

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
ARCHIVE = "Burnside-Mixed.zip"
SOURCES = {
    "Burnside-Mixed.tex": "Burnside-Mixed.tex",
    "Radical.tex": "Mixed-Radical.tex",
    "FifthLayer.tex": "Mixed-FifthLayer.tex",
}
COLLISION = {"seed.json", "HWW.json", "Index25.mjs", "Pair.mjs", "Seed.mjs", "Syllable8.mjs"}
SHIFT = {"link.json", "CheckSOS.mjs"}
DEFAULT = ("Index25", "Pair", "Census", "Rotate", "FifthLayer", "Witness", "Verify", "Orbit", "Syllable8")
CPP = (
    ("Diff", "diff", "4"),
    ("OrbitSearch", "orbit", "6", "6000000", "1"),
    ("Placement", "place", "36", "10"),
    ("CosetCover", "cover", "36", "10"),
    ("OrbitCover", "orbc", "32", "10"),
)
NODE = (*DEFAULT, "Seed", "CheckSOS", "Fold", "Rel")
INPUTS = ({"seed.json", "HWW.json", "link.json"} | {s + ".mjs" for s in NODE}
          | {s + ".cpp" for s, *_ in CPP})


def node_log(script):
    return "logs/initial.log" if script == "Fold" else f"logs/{script}.txt"


def verified_inputs(archive):
    with (HERE / "original.tsv").open(encoding="ascii", newline="") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    manifest = {row["name"]: (int(row["bytes"]), row["sha256"]) for row in rows}
    logs = {node_log(s) for s in NODE} | {f"logs/{out}.log" for _, out, *_ in CPP}
    members = INPUTS | SOURCES.keys() | logs | {"README.md", "build.sh", "check.sh"}
    if len(rows) != len(manifest) or set(manifest) != members | {ARCHIVE}:
        raise ValueError("Unexpected or duplicate manifest entries")

    def check(name, data):
        if (len(data), sha256(data).hexdigest()) != manifest[name]:
            raise ValueError(f"Size or SHA-256 mismatch for {name}")
        return data

    if archive:
        # Read only the pinned ZIP and never extract or run code from it.
        with archive.open("rb") as stream:
            raw = check(ARCHIVE, stream.read(manifest[ARCHIVE][0] + 1))
        with ZipFile(BytesIO(raw)) as z:
            names = members | {"", "logs/"}
            if sorted(z.namelist()) != sorted("Burnside-Mixed/" + n for n in names):
                raise ValueError("Unexpected Mixed archive names")
            for name in members:
                check(name, z.read("Burnside-Mixed/" + name))
        print(f"Verified the ZIP and all {len(members)} files.")

    for name, local in SOURCES.items():
        data = (HERE.parents[1] / "sources" / local).read_bytes()
        header = f"% Source Burnside-Mixed/{name} supplied 2026-12-19, recorded by codex-8e3d for #70.\n"
        if not data.startswith(header.encode()):
            raise ValueError(f"Unexpected provenance line for {name}")
        check(name, data[len(header):])

    inputs = {}
    for name in sorted(INPUTS):
        if name in COLLISION:
            folder, source = HERE.parents[2] / "burnside-collision" / "checks", "Collision"
        elif name in SHIFT:
            folder, source = HERE.parent / "shift" / "original", "Shift"
        else:
            folder, source = HERE / "original", "Mixed"
        data = (folder / name).read_bytes()
        if source != "Mixed" and name.endswith(".mjs"):
            old = f"// Burnside-{source}/{name}\n".encode()
            if not data.startswith(old):
                raise ValueError(f"Unexpected header in {name}")
            data = f"// Burnside-Mixed/{name}\n".encode() + data[len(old):]
        if name == "CosetCover.cpp":
            # Restore the single space on the otherwise empty line in the ZIP.
            lines = data.splitlines(keepends=True)
            if lines[187] != b"\n":
                raise ValueError("Unexpected CosetCover.cpp line 188")
            lines[187] = b" \n"
            data = b"".join(lines)
        inputs[name] = check(name, data)
    print(f"Verified three TeX sources and all {len(inputs)} replay inputs.")
    return inputs, check


def replay(folder, inputs, check, large):
    for name, data in inputs.items():
        (folder / name).write_bytes(data)
    env = os.environ.copy()
    for key in ("NODE_OPTIONS", "NODE_PATH", "NODE_COMPILE_CACHE", "FORCE_COLOR"):
        env.pop(key, None)

    def run(*cmd, **options):
        print("Running", *cmd, flush=True)
        return subprocess.run(cmd, check=True, cwd=folder, env=env, **options)

    def compare(log, *cmd, **options):
        out = run(*cmd, stdout=subprocess.PIPE, **options).stdout
        print(out.decode("utf-8"), end="", flush=True)
        check(log, out)
        print(f"Matched {log}.", flush=True)

    def node(script, *args):
        flags = ["--max-old-space-size=4400"] if script == "Fold" else []
        compare(node_log(script), "node", *flags, script + ".mjs", *args)

    for script in DEFAULT:
        node(script)
    node("Seed", "new-seed.json")
    check("seed.json", (folder / "new-seed.json").read_bytes())
    print("Rebuilt seed.json matches byte for byte.")

    # Use the supplied parser only on the pinned certificate.
    node("CheckSOS", "link.json")
    checker = HERE.parent / "collision" / "check_sos.py"
    result = run(sys.executable, "-B", "-E", str(checker), "--target", "L", "link.json",
                 text=True, stdout=subprocess.PIPE)
    print(result.stdout, end="", flush=True)
    if literal_eval(result.stdout) != dict(target="L", shift="16/3", mass="0", total="16/3",
                                           short=False, sufficient=False):
        raise ValueError("Unexpected strict checker result for the mixed equality")

    if large:
        node("Fold", "--one", "--scan")
        node("Rel", "--long")
        for script, binary, *args in CPP:
            run("c++", "-std=c++17", "-O3", "-UNDEBUG", script + ".cpp", "-o", binary)
            log = f"logs/{binary}.log"
            if script == "Diff":
                with (folder / "initial.txt").open("rb") as src:
                    compare(log, "./" + binary, *args, stdin=src)
            else:
                compare(log, "./" + binary, *args)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, help="also verify the original ZIP and all members")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--verify-only", action="store_true", help="check inputs without running tests")
    mode.add_argument("--large", action="store_true", help="also replay the five C++ graph checks")
    args = parser.parse_args()
    inputs, check = verified_inputs(args.archive)
    if args.verify_only:
        return
    with TemporaryDirectory(prefix="math-lean-codex-8e3d-mixed-") as name:
        replay(Path(name), inputs, check, args.large)
    print("Requested Mixed checks passed.")


if __name__ == "__main__":
    main()
