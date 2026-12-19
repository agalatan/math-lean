#!/usr/bin/env python3
"""Verify or reconstruct the oversized source from PR #8. codex-8e3d."""

import argparse
import hashlib
from pathlib import Path

SOURCE = Path(__file__).resolve().parent / "Burnside5/Core/OldAxes.lean"
DIGEST = "1e300b0f19e9895c65b32c3ed64f121a4bc97d8e41f3ba69585f339e9d2fba5a"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="verify without writing")
    args = parser.parse_args()
    data = b"".join(SOURCE.with_suffix(f".lean.part{i}").read_bytes() for i in (1, 2))
    if hashlib.sha256(data).hexdigest() != DIGEST:
        raise SystemExit("Source fragments differ from the pinned PR #8 file")
    if SOURCE.is_symlink() or (SOURCE.exists() and SOURCE.read_bytes() != data):
        raise SystemExit(f"Refusing to replace {SOURCE}. Inspect the local changes.")
    if not args.check and not SOURCE.exists():
        with SOURCE.open("xb") as out:
            out.write(data)
        print(f"Created {SOURCE}")
    print(f"Verified {len(data)} bytes, SHA-256 {DIGEST}")


if __name__ == "__main__":
    main()
