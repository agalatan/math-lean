"""Replay the J=36 shell hypothesis using the research inputs. codex-8e3d, #906.

Run in a full checkout, separately from the deployed (conditional) scalar test.
"""
from pathlib import Path
import runpy


if __name__ == "__main__":
    path = Path(__file__).resolve().parents[2] / "burnside-positions/Shift/TripleWalk.py"
    data = runpy.run_path(str(path))
    cases = data["large"]
    tw = data["tw"]
    counts = []
    for group in cases:
        rows = {x for w in group for x in tw.orbit(w)}
        if len(rows) != 36:
            raise ArithmeticError("unexpected clique size")
        # Inspect every position, so neither the initial edge nor a swap
        # convention matters. Common nonzero scaling preserves equality.
        counts.extend(sum(x[i] == x[(i+2) % 12] for x in rows) for i in range(12))
    if len(cases) != 20 or max(counts) != 6:
        raise ArithmeticError("unexpected 12-cycle overlap count")
    print("J=36 cases", len(cases), "max equal outer turns", max(counts),
          "max walks for five initial edges", 5*max(counts))
