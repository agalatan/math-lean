#!/usr/bin/env python3
"""Replay the supplied collision computations from tracked text. codex-8e3d."""

import argparse
import csv
import hashlib
import io
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
SCRIPTS = "Blocks CheckSOS Gap Index25 Lamp Module Pair Replay Search Seed Syllable8 Weights".split()
WIDTHS = """S second42 4000000 100012 40
S text42 3999928 100013 40
S k1 5999874 100012 60
S targetText 6362288 122977 52
roots33 k1 5999988 100015 60"""


def verified_inputs(archive):
    with (HERE / "original.tsv").open(encoding="ascii", newline="") as stream:
        manifest = {row["name"]: (int(row["bytes"]), row["sha256"])
                    for row in csv.DictReader(stream, delimiter="\t")}

    def checked(name, data):
        if (len(data), hashlib.sha256(data).hexdigest()) != manifest[name]:
            raise ValueError(f"Size or SHA-256 mismatch for {name}")
        return data

    # Optional source deposit in PR #62. All input bytes are pinned, whether
    # read from a checkout or from the original, previously reviewed ZIP.
    deposit = HERE.parents[2] / "burnside-collision"
    names = [name + ".mjs" for name in SCRIPTS] + ["seed.json", "meta.json", "HWW.json"]
    if not archive:
        if not deposit.is_dir():
            raise ValueError("Provide --archive PATH to replay the original ZIP without PR #62")
        source = (deposit / "sources/Burnside-Collision.tex").read_bytes()
        checked("Burnside-Collision.tex", source.partition(b"\n")[2])  # provenance line
        return {name: checked(name, (deposit / "checks" / name).read_bytes()) for name in names}

    size = manifest["Burnside-Collision.zip"][0]
    with archive.open("rb") as stream:
        raw = checked("Burnside-Collision.zip", stream.read(size + 1))
    with ZipFile(io.BytesIO(raw)) as z:
        for line in WIDTHS.splitlines():
            dictionary, key = line.split()[:2]
            names.append(f"certs/{dictionary}-{key}.bin.gz")
        return {name: checked(name, z.read("Burnside-Collision/" + name)) for name in names}


def replay(folder, inputs, args):
    for name, data in inputs.items():
        path = folder / name
        path.parent.mkdir(exist_ok=True)
        path.write_bytes(data)

    env = os.environ.copy()
    env.pop("NODE_OPTIONS", None)
    env.pop("NODE_PATH", None)

    def run(script, *options):
        print(f"Running {script}", *options, flush=True)
        result = subprocess.run(["node", script + ".mjs", *options], cwd=folder, env=env,
                                text=True, stdout=subprocess.PIPE, check=True)
        print(result.stdout, end="", flush=True)
        return result.stdout.strip()

    run("CheckSOS")  # Built-in baseline only. The original parser is not a trusted verifier.
    run("Syllable8")
    run("Gap")
    run("Seed", "rebuilt.json")  # imports Index25 and Pair
    if (folder / "rebuilt.json").read_bytes() != inputs["seed.json"]:
        raise ValueError("Rebuilt seed.json differs from the original")
    run("Lamp")
    run("Module")
    run("Blocks", "4")
    if args.radius_five:
        run("Blocks", "5")
    if args.search:
        run("Search", "3", "30000")
    if args.archive and run("Weights") != WIDTHS:
        raise ValueError("Unexpected graph scores or width bounds")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, help="verified original ZIP for the graph scores")
    parser.add_argument("--verify-only", action="store_true", help="check inputs without running Node")
    parser.add_argument("--search", action="store_true", help="include the partial coset search")
    parser.add_argument("--radius-five", action="store_true", help="also enumerate the larger Gram blocks")
    args = parser.parse_args()
    inputs = verified_inputs(args.archive)
    print("Verified the source hashes" + (" and the ZIP and five graph vectors." if args.archive else "."))
    if args.verify_only:
        return
    with TemporaryDirectory(prefix="math-lean-codex-8e3d-collision-") as name:
        replay(Path(name), inputs, args)
    print("Requested checks completed.")


if __name__ == "__main__":
    main()
