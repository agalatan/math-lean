#!/usr/bin/env python3
"""Replay the archived Descent enumeration from text inputs. codex-8e3d."""
import argparse
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

from verify_free import HERE, PROJECT, read_products, require, stream_check


def run(folder, syntax_only):
    bridge = PROJECT.parent / "burnside-bridge" / "checks"
    sources = list((HERE / "exhaust").iterdir())
    sources += [bridge / "star" / name for name in ("p34.h", "tab.h")]
    sources += [bridge / "HWW.json", PROJECT / "data" / "Products.txt",
                PROJECT / "sources" / "Burnside-Descent.tex"]
    for path in sources:
        if path.suffix not in (".mjs", ".h", ".cpp", ".txt", ".json", ".tex"):
            continue
        data = path.read_bytes()
        if path.suffix == ".h":
            headers = "algorithm array cassert cctype cstdint cstdlib cstring ctime iostream random string vector"
            data = data.replace(b"#include<bits/stdc++.h>",
                                "\n".join(f"#include <{h}>" for h in headers.split()).encode("ascii"))
        (folder / path.name).write_bytes(data)

    def call(*args, **kwargs):
        subprocess.run(args, cwd=folder, check=True, **kwargs)

    for src in ("Sphere", "Audit18", "Deeper"):
        flags = ["-fsyntax-only"] if syntax_only else ["-O3", "-o", src]
        call(os.environ.get("CXX", "c++"), "-std=c++17", *flags, src + ".cpp")
    if syntax_only:
        for path in sorted(folder.glob("*.mjs")):
            call("node", "--check", path.name)
        return
    _, terminal, _, _ = read_products()
    for src in ("Detector", "Short", "Check19", "CheckWords"):
        call("node", src + ".mjs")
    raw, prefix, result = [folder / p for p in ("raw", "prefix22", "true34")]
    with raw.open("wb") as stream:
        call("./Sphere", stdout=stream)
    call("./Audit18")
    call("node", "Audit22.mjs", "raw")
    with prefix.open("wb") as stream:
        call("node", "Sift.mjs", "raw", stdout=stream)
    with prefix.open("rb") as src, result.open("wb") as stream:
        call("./Deeper", stdin=src, stdout=stream)
    stream_check(raw.read_bytes(), prefix.read_bytes(), result.read_bytes())
    require(result.read_bytes() == terminal.encode("ascii"), "terminal set")
    print("Reproduced candidate stream, prefix22 and true34.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--syntax-only", action="store_true", help="parse sources without running the enumeration")
    opts = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="math-lean-codex-8e3d-descent-") as directory:
        run(Path(directory), opts.syntax_only)
