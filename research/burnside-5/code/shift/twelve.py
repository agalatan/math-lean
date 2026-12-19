"""codex-8e3d, #66. Exclude simultaneous length-12 relations using the swap.

Run with Python 3.10+ and a C++17 compiler. All batches have an explicit
per-case name cap. Only a completed forced table can exclude a case.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from itertools import product
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


from fractions import Fraction as Q
import integral

# J counts ordered lists before quotienting by rotations and inversion.
J_MAX = 168
CUTOFF = Q(5061238, 1000000)
POLY = [68,-120,21]


def arithmetic():
    # Short walks via the nonbacktracking recurrence. Inputs from the
    # syllable-eight scan and the stronger, single-relation Ten.mjs.
    p = [[1], [0, 1]]
    for j in range(2, 13):
        p.append(integral.add([0] + p[-1], p[-2], -5 if j == 2 else -4))
    m = [1]
    for i, count in enumerate([0, 0, 0, 0, 5*16], 1):
        poly = integral.even(p[2*i])
        assert poly[-1] == 1
        m.append(count - integral.expect(poly[:-1], m))
    assert m == [1, 5, 45, 485, 5725, 71525]
    poly = integral.even(p[12])
    assert poly[-1] == 1
    m.append(5*16*3 - integral.expect(poly[:-1], m))
    assert m[6] == 929805  # add 5*J below

    def test(rho, f, bound):
        t = integral.product(integral.h(rho), f, f)
        assert len(t) == 7 and t[-1] == 9*f[-1]**2 > 0
        base = integral.expect(t, m)
        slope = 5*t[-1]
        print("Shift", rho, "constant", base, "slope", slope,
              "upper at J =", bound, "is", base + slope*bound, flush=True)
        assert base + slope*bound < 0
        return base, slope

    assert test(5, [11,-25,5], 48*12) == (-658415,1125)
    assert 5 < CUTOFF < Q(16, 3) and J_MAX % 12 == 0
    test(CUTOFF, POLY, J_MAX)


def check_swap():
    # Normal forms in <x,y | x^5=y^5=1>.
    def inv(w):
        return w[::-1].swapcase()

    def red(w):
        s = ''
        for z in w:
            if s and s[-1] == inv(z):
                s = s[:-1]
            elif s.endswith(z+z):
                s = s[:-2]+inv(z)*2
            else:
                s += z
        return s

    def conj(w, v):
        return red(inv(v)+w+v)

    def comm(w, v):
        return red(inv(w)+conj(w, v))

    def pair(x, y):
        p = comm(y, x)
        q = comm(p, x)
        return p, conj(q, x*2), conj(q, x*3)

    p, c, d = pair('x', 'y')
    _, u, v = pair('X', conj('y', 'xx'))
    s = inv(conj(p, 'xxx'))
    assert u == conj(d, s) and v == conj(c, s)


def first_rows():
    # Common scaling sets the first entry to 1. The two exponent sums
    # then determine the last two entries. Use the central coordinate
    # of the Heisenberg image and discard proper powers.
    result = []
    for tail in product(range(1,5), repeat=9):
        t = (1,) + tail
        a, b = (-sum(t[j::2]) % 5 for j in [0,1])
        if not a or not b:
            continue
        w = t+(a,b)
        if sum(sum(w[:i:2])*w[i] for i in range(1,12,2)) % 5:
            continue
        if any(w[:i]*(12//i) == w for i in [2,4,6]):
            continue
        s = ''.join(map(str, w))
        if min(scale(u, pow(int(u[0]), -1, 5)) for u in orbit(s)) == s:
            result.append(s)
    assert len(result) == 1481
    assert sum(len(set(orbit(w))) for w in vertices(result)) == 135312
    return result


def scale(w, j):
    return ''.join(str(int(x)*j % 5) for x in w)


def orbit(w):
    for v in (w, scale(w[::-1], 4)):
        for i in range(len(v)):
            yield v[i:]+v[:i]


def canonical(w):
    return min(orbit(w))


def vertices(base):
    return sorted({canonical(scale(w, j)) for w in base for j in range(1, 5)})


def comparisons(base):
    for i, x in enumerate(base):
        for y in base[i:]:
            for j in range(1, 5):
                t = scale(y, j)
                if t != x:
                    yield x+t


def graph(base, unresolved):
    words = vertices(base)
    which = {x:i for i,x in enumerate(words)}
    adj = [0]*len(words)
    for w in unresolved:
        for j in range(1, 5):
            i, k = (which[canonical(scale(z, j))] for z in [w[:12],w[12:]])
            if i != k:
                adj[i] |= 1 << k
                adj[k] |= 1 << i
    return words, adj


def clique(words, adj, goal):
    # A vertex represents all rotations, with inverses. Work in units of 12.
    order = sorted(range(len(words)), key=lambda i:-adj[i].bit_count())
    weights, edges = [], []
    for i in order:
        size = len(set(orbit(words[i])))
        assert size in (12,24)
        weights.append(size // 12)
        edges.append(sum(1 << j for j,k in enumerate(order) if adj[i] & (1 << k)))

    calls = 0

    def search(pool, need):
        nonlocal calls
        calls += 1
        if need <= 0:
            return []
        colors = []
        rest = pool
        bound = 0
        while rest:
            color = rest
            largest = 0
            while color:
                bit = color & -color
                v = bit.bit_length() - 1
                rest ^= bit
                color ^= bit
                color &= ~edges[v]
                largest = max(largest, weights[v])
                colors.append((v, bound+largest))
            bound += largest
        for v, bound in reversed(colors):
            if bound < need:
                return None
            pool ^= 1 << v
            other = search(pool & edges[v], need - weights[v])
            if other is not None:
                return [words[order[v]]] + other
        return None

    result = search((1 << len(words)) - 1, goal)
    print("Searched", calls, "nodes", flush=True)
    return result


def run(exe, words, jobs, cap, a=1, b=1, extra=0):
    def part(chunk):
        proc = subprocess.run([str(exe), str(cap), str(a), str(b), str(extra)],
                              input='\n'.join(chunk)+'\n', text=True,
                              capture_output=True, check=True)
        table = [line.split() for line in proc.stdout.splitlines()]
        assert [x for x,_,_ in table] == chunk
        assert all(0 <= int(n) <= int(m) <= cap for _,n,m in table)
        return [v for v,n,_ in table if int(n) == 0]

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        out = sorted(v for group in pool.map(part, [words[i::jobs] for i in range(jobs)])
                     for v in group)
    print("Cap", cap, "powers", a, b, "extra", extra, "remaining", len(out), flush=True)
    return out


def check(exe, jobs):
    check_swap()
    base = first_rows()
    for cap, expected in [(5000,956), (40000,553), (240000,315)]:
        base = run(exe, base, jobs, cap)
        assert len(base) == expected
    for (a,b), expected in zip(product([1,2], repeat=2), [302,282,279,261]):
        base = run(exe, base, jobs, 180000, a, b, 1)
        assert len(base) == expected
    pairs = list(comparisons(base))
    assert len(pairs) == 136503
    remaining = run(exe, pairs, jobs, 20000)
    assert len(remaining) == 52103

    def exclude(rows, edges, units):
        vs, adj = graph(base, rows)
        assert len(vs) == 1028 and sum(x.bit_count() for x in adj) == 2*edges
        print("Vertices", len(vs), "edges", edges, flush=True)
        witness = clique(vs, adj, units)
        assert witness is None, witness
        print("At most", units-1, "cyclic orbits", flush=True)

    exclude(remaining, 201024, 49)
    remaining = run(exe, remaining, jobs, 50000)
    assert len(remaining) == 18819
    exclude(remaining, 72471, 23)
    remaining = run(exe, remaining, jobs, 120000)
    assert len(remaining) == 5269
    exclude(remaining, 20150, 1 + J_MAX//12)
    print("Verified J <=", J_MAX, flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--arithmetic-only", action="store_true",
                        help="assume the relation bound and check its consequences")
    args = parser.parse_args()
    arithmetic()
    if args.arithmetic_only:
        raise SystemExit(0)
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    with TemporaryDirectory(prefix="math-lean-codex-8e3d-twelve-") as tmp:
        binary = Path(tmp) / 'twelve'
        subprocess.run(["c++", "-std=c++17", "-O3", "-UNDEBUG",
                        str(Path(__file__).with_suffix('.cpp')), "-o", str(binary)], check=True)
        check(binary, args.jobs)
