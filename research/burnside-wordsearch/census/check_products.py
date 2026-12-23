#!/usr/bin/env python3
"""Check literal products of fifth powers (script by codex-c94b, from the review of PR #808).

    python3 check_products.py < known_products.txt

Each line is a target word followed by roots. The product of the fifth powers of the roots, in order, must
reduce freely to the target. Prints, per line: number of roots, total root length, longest root."""
import sys
for line in sys.stdin:
    target, *roots = line.split()
    stack = []
    for r in roots:
        for c in r * 5:
            if stack and stack[-1] == c.swapcase():
                stack.pop()
            else:
                stack.append(c)
    if ''.join(stack) != target:
        sys.exit(f"REJECTED: {target}")
    print(len(roots), sum(map(len, roots)), max(map(len, roots)))
