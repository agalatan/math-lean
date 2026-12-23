"""codex-8e3d · #758. Integral length and quadratic shifts at heavy perimeter 65.

Run from repository root with python3 -B. Needs Node 20+, no external packages.
"""
from collections import Counter
from itertools import combinations, product
import json
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, "research/burnside-star/rank")
from Width import J2, K, Y1, Y2, types, rows, sub, weight  # noqa: E402

T = "AABAb AABab AAbAB AAbaB".split()
FIRST = "A B Ab AB AAb AAB Abb ABB AAbb AABB ABab ABaB ABAb".split()
FIVE = types(5)
WORDS = FIRST + FIVE


def signed(c):
    return c if c < 3 else c-5


def ex(w):
    return tuple(w.count(x)-w.count(x.upper()) for x in "ab")


def profiles(matrix, target, eps, cap):
    # Width.py, keeping generator slots. The four-use bound on T is Cut §2.
    basis = [next(w for w in FIVE if matrix[w][13:] == tuple(int(i == k) for i in range(10)))
             for k in range(10)]
    free = sorted(set(FIVE)-set(basis))
    assert len(free) == 6
    for vals in product(K, repeat=6):
        c = dict(zip(free, vals))
        rem = target
        for w in free:
            rem = sub(rem, matrix[w], c[w])
        c.update(zip(basis, rem[13:]))
        for w in basis:
            rem = sub(rem, matrix[w], c[w])
        assert not any(rem[13:]) and len({c[w] for w in T}) == 1
        c.update(zip(FIRST, rem[:13]))
        cost = sum(len(w)*weight(c[w]) for w in WORDS)
        if not any(c[w] for w in T):
            cost += 20
        if cost > cap:
            continue
        error = [eps*i + sum(signed(c[w])*ex(w)[i] for w in WORDS) for i in (0, 1)]
        assert all(t % 5 == 0 for t in error)
        low = cost + sum(abs(t)//5 for t in error)
        if low <= cap:
            yield low, c


def supports(c, budget):
    # Sign ±1 keeps a single occurrence, 0 allows all differences.
    special = [] if any(c[w] for w in T) else T
    base = {w: (signed(c[w]) if weight(c[w]) == 1 else 0)
            for w in WORDS if len(w) > 1 and c[w]}
    optional = [w for w in WORDS if len(w) > 1 and w not in special and
                weight(c[w]) <= 1 and 2*len(w) <= budget]

    def visit(extra, spare, start, n):
        # Only inclusion-maximal relaxations need testing.
        if not any(w not in extra and 2*len(w) <= spare for w in optional):
            for chosen in combinations(special, n):
                yield base | dict.fromkeys(extra + chosen, 0)
            return
        for i in range(start, len(optional)):
            w = optional[i]
            if 2*len(w) <= spare:
                yield from visit(extra + (w,), spare-2*len(w), i+1, n)

    if special:
        for n in range(2, min(4, 2+budget//10)+1):
            yield from visit((), budget-10*(n-2), 0, n)
    else:
        yield from visit((), budget, 0, 0)


def get_jet():
    # Use just the collector definition, skipping unrelated STAR_WEIGHTS tests.
    source = Path("research/burnside-star/code/circuits/Jet.mjs").read_text()
    assert "const second=collector(true)" in source
    code = source[:source.index("const {N,vector,insert,relation,lifts,")]
    code = code.replace("../../../burnside-5/tools/hww.mjs", "./research/burnside-5/tools/hww.mjs")
    code = code.replace("import {checkLift} from './Lift25.mjs'", "")
    code += """
const {pivots, shift, word, collect, stats} = collector(true)
assert.deepEqual(stats(), [31,51,84])
function compress(u) {
  const v=u.map(x=>x%5), out=[]
  for(let i=0;i<v.length;i++){
    const p=pivots[i]
    if(!p)out.push(v[i])
    else if(v[i]) {
      const f=5-v[i]
      for(let j=0;j<p.length;j+=2)v[p[j]]=(v[p[j]]+f*p[j+1])%5
    }
  }
  assert.equal(out.length,84)
  return out
}
function cells(w) {
  const [g,e]=collect(word(w))
  assert(!g.some(Boolean))
  const v=e.map(x=>x%5), x=shift(v,1), y=shift(v,2)
  return [v,x,y,shift(x,1),shift(x,2),shift(y,1),shift(y,2)].map(compress)
}
console.log(JSON.stringify(JSON.parse(process.argv[1]).map(cells)))
"""
    keys = [J2, Y1, Y2] + WORDS
    # The heavy conjugator is fixed in the quadratic action by the 25 states.
    args = json.dumps([J2, "ABA" + Y1*5 + "aba", "aaB" + Y2*5 + "bAA"] + [w*5 for w in WORDS])
    output = subprocess.check_output(["node", "--input-type=module", "-e", code, args], text=True)
    data = json.loads(output.splitlines()[-1])
    assert len(data) == len(keys)
    return {w: [int.from_bytes(bytes(v), "little") for v in group] for w, group in zip(keys, data)}


# One mod-five coefficient per byte. Before reduction a byte is at most 4*4+4*4.
TABLE = bytes(n % 5 for n in range(256))


def mod5(n):
    return int.from_bytes(n.to_bytes(84, "little").translate(TABLE), "little")


def reduce_row(pivots, v):
    for index, row in pivots.items():
        x = (v >> index) & 255
        if x:
            v = mod5(v + (5-x)*row)
    return v


def extend(pivots, v):
    v = reduce_row(pivots, v)
    if v:
        index = ((v & -v).bit_length()-1)//8*8
        m = pow((v >> index) & 255, -1, 5)
        pivots[index] = mod5(v*m)


def possible(jet, terms, delta):
    pivots, choices = {}, []
    for w, k in terms.items():
        _, x, y, xx, yx, xy, yy = jet[w]
        if not k or all(n % 5 == 0 for n in ex(w)):
            for v in jet[w][1:]:
                extend(pivots, v)
        else:
            extend(pivots, mod5(yx+4*xy))
            lin, quad = (x, xx) if ex(w)[1] % 5 else (y, yy)
            choices.append([mod5((k*h % 5)*lin + (k*h*(h-1)//2 % 5)*quad) for h in K])

    stack = []
    for options in choices:
        stack.append((options, pivots.copy()))
        # h=1,2 span all five options.
        for v in options[1:3]:
            extend(pivots, v)

    def visit(i, d):
        if i < 0:
            return True
        options, before = stack[i]
        for v in options:
            r = mod5(d+4*v)
            if not reduce_row(before, r) and visit(i-1, r):
                return True
        return False

    return not reduce_row(pivots, delta) and visit(len(stack)-1, delta)


def check():
    j, y, z, *data = rows([J2, Y1*5, Y2*5] + [w*5 for w in WORDS])
    matrix = dict(zip(WORDS, data))
    for k, w in enumerate(FIRST):
        assert matrix[w] == tuple(int(i == k) for i in range(23))
    assert ex(J2) == (0, 0) and ex(Y1) == ex(Y2) == (0, 1)
    jet = get_jet()
    assert not any(jet["A"] + jet["B"])
    for cap, eps, Y, target, total in [(95, 1, Y1, sub(j, y), 362),
                                       (109, -1, Y2, sub(j, z, -1), 6498)]:
        tested = Counter()
        for low, c in profiles(matrix, target, eps, cap):
            delta = mod5(jet[J2][0] + (-eps % 5)*jet[Y][0])
            for w, k in c.items():
                delta = mod5(delta + (-k % 5)*jet[w][0])
            for support in supports(c, cap-low):
                tested[low] += 1
                assert not possible(jet, support, delta)
        assert sum(tested.values()) == total
        print(Y, "rejected supports by lower bound", sorted(tested.items()))
        print("Full perimeter at least", 5*(13+cap+2))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check()
