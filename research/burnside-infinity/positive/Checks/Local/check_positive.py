"""Cross-check full.csv by simultaneous rounds on literal words, n <= 14."""
from csv import DictReader
from itertools import product
from pathlib import Path


def close(n):
    words = [''.join(t) for i in range(n + 1) for t in product('ab', repeat=i)]
    classes = {w: w for w in words}
    for w in words:
        if 5 * len(w) <= n:
            classes[w * 5] = ''
    while True:
        # Relabel every word using connected components of a graph of
        # required identifications among OLD classes. No edge table is reused.
        representatives = {}
        graph = {r: set() for r in classes.values()}

        def pair(label, x, y):
            r = representatives.setdefault((label, classes[x]), classes[y])
            s = classes[y]
            if r != s:
                graph[r].add(s)
                graph[s].add(r)

        for w in words:
            if len(w) == n:
                break
            for c in 'ab':
                pair(c + 'R', w, w + c)
                pair(c + 'L', w, c + w)
                pair(c + 'r', w + c, w)
                pair(c + 'l', c + w, w)

        if not any(graph.values()):
            break
        rename = {}
        for r in graph:
            if r in rename:
                continue
            todo = [r]
            while todo:
                u = todo.pop()
                if u not in rename:
                    rename[u] = r
                    todo.extend(graph[u])
        classes = {w: rename[r] for w, r in classes.items()}

    old = {r for w, r in classes.items() if len(w) < n}
    front = [w for w, r in classes.items() if r not in old]
    return (len(set(classes.values())), len({classes[w] for w in front}),
            len(front), (front[0] or 'epsilon') if front else '-')


def main():
    with Path(__file__).with_name('full.csv').open() as f:
        rows = {int(r['radius']): r for r in DictReader(f)}
    for n in range(15):
        r = rows[n]
        expected = (int(r['classes']), int(r['frontier_classes']),
                    int(r['frontier_words']), r['first_word'])
        actual = close(n)
        assert actual == expected, (n, actual, expected)
        print(n, *actual)


if __name__ == '__main__':
    main()
