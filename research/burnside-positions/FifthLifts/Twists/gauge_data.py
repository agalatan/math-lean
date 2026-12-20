"""Generate compact route certificates for Gauge.lean from the two basis files."""
from pathlib import Path
import sys
import textwrap

base = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(base))
from basis_check import N, advance, ends, model, paths, walk, pivot


def packed(path):
    ids = {model(i): i for i in range(N)}
    pivots, seen = set(), set()
    for row, line in enumerate(path.read_text().splitlines()):
        word, i = line.split()
        es = walk(word, model(int(i)))
        pivots.add(pivot(path.name, row, es-seen))
        seen.update(es)
    routes = paths(set(ids)-pivots)
    table = []
    for q in ids:
        for i, t in enumerate('xy'):
            v = ends(q)[i]
            _, p = routes[v]
            power = sum(1 if c.islower() else -1 for c in advance(p, q, t)) % 5
            n = (N if i == 0 and v == ends(model(0))[0] else ids[p])*5 + power
            table.append(''.join(chr(ord('A') + (n//26**j) % 26) for j in range(3)))
    return ''.join(table)


if __name__ == '__main__':
    data = []
    for name in ('positive', 'negative'):
        path = base / (name+'.txt')
        value = packed(path)
        data.append('private def ' + name + ' := decodeTable "\n' + '\n'.join(
            textwrap.wrap(value, 90)) + '\n"\n')
    print('\n'.join(data),end='')
