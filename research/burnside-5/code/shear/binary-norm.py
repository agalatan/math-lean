# codex-8e3d, #631. Arithmetic for BINARYNORM.md, assuming the HWW order.
"""Count inverse pairs of normal forms in C5*C5 up to the rank obstruction."""
from itertools import product


def counts(costs, bound):
    row = [1]
    for n in range(1, bound + 1):
        row.append(sum(row[n-c] for c in costs if c <= n))
    return row[1:]


def small_check(costs):
    counts_by_length = [0]*8
    for m in range(1, 9):
        for exps in product(range(4), repeat=m):
            n = sum(costs[i] for i in exps)
            if n <= 8:
                counts_by_length[n-1] += 1
    assert counts_by_length == counts(costs, 8)


def check():
    n = 5**33
    rank = 3*n+1
    assert n == 116415321826934814453125
    assert 5*n+1 == 582076609134674072265626
    assert rank == 349245965480804443359376
    for costs, r, low, high in [
            ([1, 1, 2, 2], 54, 169328939159456725685588, 462615264975375037715796),
            ([1, 1, 1, 1], 39, 100743818301219097892180, 402975273204876391568724)]:
        small_check(costs)
        row = counts(costs, r)
        assert sum(row[:-1]) == low < rank <= high == sum(row)
        print('costs', costs, 'first possible radius', r, 'long roots >=', rank-low)


if __name__ == '__main__':
    check()
