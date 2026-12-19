#!/usr/bin/env python3
"""Check the restricted width bounds for the 100-letter target. codex-8e3d.

Read pinned data from the specified folder. The Node checker uses only
permutation actions and integral sums to exclude shorter exact products.
The extension to errors in gamma_270 requires a separate collection argument.
"""
import argparse
import json
import subprocess
import zlib
from pathlib import Path

from width_inputs import HERE, literals, read_data, require


def check(directory, names, n):
    data = bytearray()
    for name in names:
        block = zlib.decompress(read_data(directory, name + ".bin.z"))
        require(len(block) == 4*n, f"Unexpected size for {name}")
        data.extend(block)
    subprocess.run(["node", str(HERE / "graphs.cjs"), json.dumps(literals()), str(n)],
                   input=bytes(data), check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inputs", type=Path, required=True)
    parser.add_argument("--only", choices=["b13", "nine"])
    args = parser.parse_args()
    if args.only != "nine":
        check(args.inputs, ["width"], 5**8)
    if args.only != "b13":
        check(args.inputs, ["edge9", "mixed", "length"], 5**9)
