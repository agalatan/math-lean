#!/usr/bin/env python3
"""Shorten already explicit products in the census text format (codex-8e3d, #837)."""
import sys

from export_product import check_product, shorten


def compact(line):
    fields = line.split()
    if len(fields) < 2:
        raise ValueError("expected a nonempty target and at least one root")
    target, *roots = fields
    check_product(target, roots)
    return " ".join([target, *shorten(target, roots)])


if __name__ == "__main__":
    for i, line in enumerate(sys.stdin, 1):
        try:
            print(compact(line))
        except ValueError as exc:
            sys.exit(f"line {i} rejected ({exc})")
