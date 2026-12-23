"""Reformat the repository HWW rows for J2Lifts.cpp."""
import json
import sys
from pathlib import Path

src = Path(sys.argv[1]) / 'research/burnside-collision/checks/HWW.json'
rows = json.loads(src.read_bytes())
assert len(rows) == 151
for (j, i), tail in rows:
    print(j, i, len(tail), *tail)
