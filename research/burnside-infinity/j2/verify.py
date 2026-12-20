"""Small independent replays for the J1 and J2 notes. No third-party packages."""
import argparse
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def replay(name, *args, node=False):
    path = HERE / name
    cmd = ["node"] if node else [sys.executable, "-B"]
    print(f"Checking {name} {' '.join(args)}".rstrip(), flush=True)
    subprocess.run([*cmd, path.name, *args], cwd=path.parent, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--width", action="store_true", help="also check degree-nine exclusions")
    parser.add_argument("--node", action="store_true", help="also check HWW prefixes and orders with Node")
    opts = parser.parse_args()
    if not __debug__:
        parser.error("Assertions must be enabled")
    for test in ("reconstruct", "pentagon", "small", "Trap44"):
        replay(f"control/{test}.py")
    for name in ("halfwin", "second", "seed50"):
        replay("control/seedliteral.py", name + "-steps.txt")
    for test in ("FiveRows", "HWW/Literal", "Two/Syllables/squared/witness"):
        replay(f"search/{test}.py")
    for test in ("shape", "shorten", "check", "degree8"):
        replay(f"grid/{test}.py")
    for test in ("Triple", "Ten", "Coefficients", "Primitive"):
        replay(f"width/{test}.py")
    if opts.width:
        for test in ("Lower", "Fourteen"):
            replay(f"width/{test}.py")
    if opts.node:
        replay("search/HWW/Check.mjs", node=True)
        replay("grid/Orders.mjs", node=True)
    print("Selected checks passed.")


if __name__ == "__main__":
    main()
