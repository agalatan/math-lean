#!/usr/bin/env python3
"""Check the Membership deposit and replay the supplied computations. codex-8e3d, #72."""

import argparse
import csv
from hashlib import sha256
from io import BytesIO
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
ARCHIVE = "Burnside-Membership.zip"
SOURCES = {
    "Burnside-Membership.tex": "Burnside-Membership.tex",
    "TwoNorms.tex": "Membership-TwoNorms.tex",
}
NODE = (
    "MixedIdentity", "Expression", "Canon", "OrbitTest", "Extraspecial", "ConjugateSpan",
    "Seven", "Sift", "Minimize", "LengthSix", "Sparse", "TwoNorms", "FourNorms",
)
CPP = {"IndexJ": (), "Bound": ("14", "38", "-1", "-1", "-1", "-1", "-1", "-1")}
DEFAULT = (*NODE, "IndexJ")
ALL = (*DEFAULT, "Bound")
SHARED = {"seed.json", "hww.json", "Index25.mjs", "Pair.mjs"}
INPUTS = (SHARED | {"Central.mjs", "target.mjs", "tails.json"}
          | {name + ".mjs" for name in NODE} | {name + ".cpp" for name in CPP})


def shared_input(name):
    """Reconstruct the original member from its Collision counterpart."""
    shared = HERE.parents[2] / "burnside-collision" / "checks"
    if name == "hww.json":
        return (shared / "HWW.json").read_bytes() + b"\n"
    data = (shared / name).read_bytes()
    if name.endswith(".mjs"):
        old = f"// Burnside-Collision/{name}\n".encode()
        if not data.startswith(old):
            raise ValueError(f"Unexpected header in {name}")
        data = f"// Burnside-Membership/{name}\n".encode() + data[len(old):]
        if name == "Pair.mjs":
            data = data.replace(b"'HWW.json'", b"'hww.json'", 1)
    return data


def verified_inputs(archive):
    with (HERE / "original.tsv").open(encoding="ascii", newline="") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    manifest = {row["name"]: (int(row["bytes"]), row["sha256"]) for row in rows}
    logs = {f"logs/{name}.txt" for name in ALL}
    members = INPUTS | SOURCES.keys() | logs | {"README.md", "check.sh"}
    if len(rows) != len(manifest) or set(manifest) != members | {ARCHIVE}:
        raise ValueError("Unexpected or duplicate manifest entries")

    def check(name, data):
        if (len(data), sha256(data).hexdigest()) != manifest[name]:
            raise ValueError(f"Size or SHA-256 mismatch for {name}")
        return data

    if archive:
        # Only the pinned ZIP is opened. No member is extracted or executed.
        with archive.open("rb") as stream:
            raw = check(ARCHIVE, stream.read(manifest[ARCHIVE][0] + 1))
        with ZipFile(BytesIO(raw)) as z:
            names = members | {"", "logs/"}
            if sorted(z.namelist()) != sorted("Burnside-Membership/" + n for n in names):
                raise ValueError("Unexpected Membership archive names")
            for name in members:
                check(name, z.read("Burnside-Membership/" + name))
        print(f"Verified the ZIP and all {len(members)} files.")

    for name, local in SOURCES.items():
        data = (HERE.parents[1] / "sources" / local).read_bytes()
        header = f"% Source Burnside-Membership/{name} supplied 2026-12-19, recorded by codex-8e3d for #72.\n"
        if not data.startswith(header.encode()):
            raise ValueError(f"Unexpected provenance line for {name}")
        check(name, data[len(header):])

    inputs = {}
    for name in sorted(INPUTS):
        data = shared_input(name) if name in SHARED else (HERE / "original" / name).read_bytes()
        if name == "tails.json":
            data += b"\n"  # Restore the archive's trailing blank line.
        inputs[name] = check(name, data)
    print(f"Verified both TeX sources and all {len(inputs)} replay inputs.")
    return inputs, check


def replay(folder, inputs, check, programs):
    for name, data in inputs.items():
        (folder / name).write_bytes(data)
    env = os.environ.copy()
    for key in ("NODE_OPTIONS", "NODE_PATH", "NODE_COMPILE_CACHE", "FORCE_COLOR"):
        env.pop(key, None)

    def run(*cmd, **options):
        print("Running", *cmd, flush=True)
        return subprocess.run(cmd, check=True, cwd=folder, env=env, **options)

    for name in programs:
        if name in NODE:
            # Several scripts accept an optional import path. Use only their
            # default local Pair.mjs, never a path from the command line.
            cmd = ("node", name + ".mjs")
        else:
            run("c++", "-std=c++17", "-O3", "-UNDEBUG", name + ".cpp", "-o", name)
            cmd = ("./" + name, *CPP[name])
        out = run(*cmd, stdout=subprocess.PIPE).stdout
        print(out.decode("utf-8"), end="", flush=True)
        log = f"logs/{name}.txt"
        check(log, out)
        print(f"Matched {log}.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, help="also verify the original ZIP and all members")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--verify-only", action="store_true", help="check inputs without running tests")
    mode.add_argument("--only", choices=ALL, help="run just the selected check")
    mode.add_argument("--large", action="store_true", help="also replay the large Bound graph")
    args = parser.parse_args()
    inputs, check = verified_inputs(args.archive)
    if args.verify_only:
        return
    programs = ALL if args.large else DEFAULT
    if args.only:
        programs = (args.only,)
    with TemporaryDirectory(prefix="math-lean-codex-8e3d-membership-") as name:
        replay(Path(name), inputs, check, programs)
    print(f"Matched all {len(programs)} requested Membership transcripts.")


if __name__ == "__main__":
    main()
