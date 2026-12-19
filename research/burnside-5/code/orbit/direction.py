"""codex-8e3d, #74. Check the first-adjacency obstruction in the six coordinates."""
import json
from itertools import product
from pathlib import Path

if not __debug__:
    raise SystemExit("Enable assertions.")
field = range(5)
grid = tuple(product(field, repeat=2))
forms = json.loads((Path(__file__).parent.parent / "mixed/forms.json").read_text())


# Coefficients in order 1, X, P, X², XP, P² in the truncated ring.
def monomial(i, j):
    return tuple(a % 5 for a in (1, i, j, i*(i-1)//2, i*j, j*(j-1)//2))


basis = [monomial(*ij) for ij in ((0, 0), (1, -1), (-1, -2), (-1, -1), (-2, -1), (-2, -2))]


def combine(v, rows):
    return tuple(sum(a*b for a, b in zip(v, col)) % 5 for col in zip(*rows))


assert len(forms) == len(grid)
for (i, j), (v, _) in zip(grid, forms):
    assert len(v) == 6 and combine(v, basis) == monomial(i, j)
assert len({combine(v, basis) for v in product(field, repeat=6)}) == 5**6

e = combine((1, 3, 1, 0, 0, 0), basis)
assert e == (0, 2, 0, 1, 4, 1)
line = {combine([k], [e]) for k in range(1, 5)}
ideals = set()
for i, j in grid[1:]:
    # D, XD and PD span the ideal, since all cubic terms vanish.
    d = (0,) + monomial(i, j)[1:]
    rows = (d, (0, 0, 0, i, j, 0), (0, 0, 0, 0, i, j))
    ideal = frozenset(combine(v, rows) for v in product(field, repeat=3))
    assert len(ideal) == 125 and line.isdisjoint(ideal)
    ideals.add(ideal)
assert len(ideals) == 6
print("All 25 entries, 24 nonzero directions, 6 ideals. No nonzero multiple of e.")
