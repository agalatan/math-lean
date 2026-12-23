"""codex-8e3d · #769. Heavy perimeter 85. From the repository root with python3 -B."""

from itertools import product, combinations
from importlib import import_module
import sys

sys.path.insert(0, "research/burnside-5/code/shear")
L = import_module("pentagon-light")
from Cut import translations
from Width import J2, rows, weight, sub, K

T, FIRST, FIVE, WORDS, ex, signed = L.T, L.FIRST, L.FIVE, L.WORDS, L.ex, L.signed
possible, mod5, extend, reduce_row = L.possible, L.mod5, L.extend, L.reduce_row
PAIRS = [
    ((a[1:], 1 if a[0] == "+" else -1), (b[1:], 1 if b[0] == "+" else -1))
    for x, y in [
        ("-AABabab +AAbabaB", "-AAbABAbAbb +AAbbAbABAb"),
        ("-AABaBab +AAbaBaB", "+AABAbABABB -AABBABAbAB"),
    ]
    for a, b in product(x.split(), y.split())
]
heavy = sorted({w for pair in PAIRS for w, eps in pair})


def charge(word):
    v = translations(word)
    assert all(c % 5 == 0 for u in v for c in u)
    return sum(sum(u) for u in v) // 5 % 5


def data():
    j, *rest = rows([J2] + [w * 5 for w in WORDS + heavy])
    matrix = dict(zip(WORDS + heavy, rest))
    for k, w in enumerate(FIRST):
        assert matrix[w] == tuple(int(i == k) for i in range(23))
    # Append eight unplaced power queries to the S167 collector call.
    L.WORDS = WORDS + heavy
    try:
        jet = L.get_jet()
    finally:
        L.WORDS = WORDS
    assert not any(jet["A"] + jet["B"])
    return j, matrix, jet


def placed(jet, w, h, z):
    p, x, _, xx, yx, xy, _ = jet[w]
    assert ex(w)[1] % 5
    return mod5(p + h * x + (h * (h - 1) // 2 % 5) * xx + z * yx + (4 * z % 5) * xy)


def placements(jet, pair):
    full = {}
    for w in WORDS:
        for v in jet[w]:
            extend(full, v)
    for h, z, t, r in product(K, repeat=4):
        (u, e), (v, f) = pair
        delta = mod5(jet[J2][0] + (-e % 5) * placed(jet, u, h, z) + (-f % 5) * placed(jet, v, t, r))
        if not reduce_row(full, delta):
            yield (h, z, t, r), delta


def prep(matrix):
    # Invert the triangular set of central columns just once.
    units = [
        next(w for w in FIVE if matrix[w][13:] == tuple(int(i == k) for i in range(10)))
        for k in range(10)
    ]
    free = sorted(set(FIVE) - set(units))
    assert len(free) == 6

    def solve(rem):
        c = dict(zip(units, rem[13:]))
        for w in units:
            rem = sub(rem, matrix[w], c[w])
        assert not any(rem[13:])
        c.update(zip(FIRST, rem[:13]))
        return c

    return free, solve, [solve(matrix[w]) for w in free]


def profiles(pair, j, matrix, aux):
    free, solve, bases = aux
    error0 = [sum(e * ex(w)[i] for w, e in pair) for i in (0, 1)]
    for w, e in pair:
        j = sub(j, matrix[w], e)
    init = solve(j)
    forms = [(w, val, tuple(b[w] for b in bases)) for w, val in init.items()]
    charges = {w: charge(w * 5) for w in FIVE if w not in T}
    targetcharge = (charge(J2) - sum(e * charge(w * 5) for w, e in pair)) % 5
    for vals in product(K, repeat=6):
        c = dict(zip(free, vals))
        for w, v, (a, b, d, f, g, h) in forms:
            c[w] = (
                v
                - a * vals[0]
                - b * vals[1]
                - d * vals[2]
                - f * vals[3]
                - g * vals[4]
                - h * vals[5]
            ) % 5
        assert len({c[w] for w in T}) == 1
        q = (targetcharge - sum(t * c[w] for w, t in charges.items())) % 5
        assert q == 4
        cost = sum(len(w) * weight(c[w]) for w in WORDS)
        extra = 4 if not any(c[w] for w in T) and q else 0
        cost += 5 * extra
        error = [error0[i] + sum(signed(c[w]) * ex(w)[i] for w in WORDS) for i in (0, 1)]
        assert all(t % 5 == 0 for t in error)
        low = cost + sum(abs(t) // 5 for t in error)
        yield low, c


def hfit(jet, pair):
    positions = list(placements(jet, pair))
    assert len(positions) == 25
    d = dict((a[:2], r) for a, r in positions)
    assert len(d) == 25
    d0 = d[0, 0]
    h = mod5(d[1, 0] + 4 * d0)
    hh = mod5(d[2, 0] + 4 * d0 + 3 * h)
    z = mod5(d[0, 1] + 4 * d0)
    assert all(
        v == mod5(d0 + t * h + (t * (t - 1) // 2 % 5) * hh + k * z) for (t, k), v in d.items()
    )
    # Synthetic singleton b records the two heavy shifts jointly. Its
    # free commutator coordinate can be negated without changing the set.
    assert "b" not in jet
    jet = jet | {"b": [0, mod5(4 * h), 0, mod5(4 * hh), z, 0, 0]}
    return d0, jet


def check_support(jet, c, budget, delta):
    base = {w: (signed(c[w]) if weight(c[w]) == 1 else 0) for w in WORDS if len(w) > 1 and c[w]}
    base["b"] = 1
    special = [] if c[T[0]] else T
    choices = [
        w
        for w in WORDS
        if len(w) > 1 and w not in special and weight(c[w]) <= 1 and 2 * len(w) <= budget
    ]

    def seek(terms, opts, rem):
        opts = [w for w in opts if 2 * len(w) <= rem]
        piv = {}
        for w in terms:
            for v in jet[w][1:]:
                extend(piv, v)
        v = reduce_row(piv, delta)
        if v:
            # At least one type contributing to this residual coordinate is missing.
            ix = ((v & -v).bit_length() - 1) // 8 * 8
            required = [
                w
                for w in opts
                if w not in terms and any((reduce_row(piv, u) >> ix) & 255 for u in jet[w][1:])
            ]
        elif possible(jet, terms, delta):
            return True
        else:
            required = opts.copy()
        # Branch on the first participating relaxation among required.
        for w in required:
            opts.remove(w)
            if seek(terms | {w: 0}, opts, rem - 2 * len(w)):
                return True
        return False

    for n in range(2 if special else 0, min(len(special), 2 + budget // 10) + 1):
        for chosen in combinations(special, n):
            if seek(base | dict.fromkeys(chosen, 0), choices, budget - max(0, n - 2) * 10):
                return True
    return False


def reflection():
    def flip(w):
        return w.translate(str.maketrans("bB", "Bb"))

    assert J2[::-1].swapcase() in flip(J2) * 2
    for pair, mate in zip(PAIRS[:4], PAIRS[6:] + PAIRS[4:6]):
        for (u, e), (v, f) in zip(pair, mate):
            assert e == -f and v == flip(u)


def main():
    reflection()
    j, matrix, jet = data()
    aux = prep(matrix)
    cap = 97
    for pair, expected in zip(PAIRS[:4], (21, 38, 106, 80), strict=True):
        d0, jj = hfit(jet, pair)
        n = 0
        for low, c in profiles(pair, j, matrix, aux):
            if low > cap:
                continue
            delta = d0
            for w in WORDS:
                delta = mod5(delta + (-c[w] % 5) * jet[w][0])
            n += 1
            assert not check_support(jj, c, cap - low, delta)
        assert n == expected
        print(pair, "cap", cap, "rejected profiles", n, "perimeter >=", 5 * (17 + cap + 2))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
