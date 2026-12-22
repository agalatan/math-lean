"""codex-8e3d, #572. Exact local checks for ADIANCASCADE.md. Python 3."""
import runpy

source = runpy.run_path("research/burnside-5/code/shear/adian-turns.py")
images = source['IMAGES']
T, L = source["TIE"], source["LONG"]
F, G = "xyxy"+L, "yxxyxyxxyxy"+L
# Tiles numbered 0,1 are uncharged; 2 through 10 are charged.
rules = [
    (T, "YXYXY"), (L, "XXYXXYX"),
    ("xx", "XXX"), ("yy", "YYY"),
    (L, "xxxYXXYX"), (L, "XXYxxxYX"),
    (F, "YXYXYxxYXXYX"),
    (G, "XYXyxyxyXYXYxYXXYX"), (G, "XYXXYXYXXYXYxYXXYX"),
    (L[1:], "YXXYXXYX"), (L[:-1], "XXYXXYXX")
]
# Use tiles even where free cancellation would occur. This overcounts.
def check(ok):
    if not ok:
        raise ValueError("certificate failed")


def inputs():
    # The ternary word is square-free, so the adjacent letters have
    # opposite parity and distinct labels. Use all such pairs.
    for a in images:
        for b in images:
            if a.lower() != b.lower() and a.isupper() != b.isupper():
                s = source["blocks"](images[a]+images[b])
                check(len(s) == 486)
                yield s


def decode(a, b):
    # Return original strings emitted at the respective positions of b.
    if len(a) == len(b):
        return list(a)
    if len(a) == len(b)+1:
        return [a[:2]]+list(a[2:])
    check(len(a)+1 == len(b))
    return [a[0], ""]+list(a[1:])


def local(w, n, first=True, allow_charge=True):
    # Generate n outputs, possibly starting at any position of the
    # first tile. Keep the decoding and a trace of all intersected tiles.
    if n <= 0:
        yield "", [], ()
        return
    check(bool(w))
    for k, (a, b) in enumerate(rules + [(w[0], w[0])]):
        charged = 2 <= k < len(rules)
        if not w.startswith(a) or (charged and not allow_charge):
            continue
        for offset in range(len(b) if first else 1):
            t = b[offset:]
            for tail, dec, trace in local(w[len(a):], n-len(t), False,
                                           allow_charge and not charged):
                item = (k if k < len(rules) else a, offset)
                yield (t+tail)[:n], (decode(a,b)[offset:]+dec)[:n], (item,)+trace


def windows():
    # At most 15 entered tiles. First consumes <=19 and each other
    # complete input except last <=8/7 of its output, last <=19.
    return {w[i:i+60] for w in inputs() for i in range(243)}


def check_decoder():
    labels = {}
    for w in windows():
        for v, dec, trace in local(w, 15):
            check(len(v) == len(dec) == 15)
            check(labels.setdefault(v, dec[7]) == dec[7])
    check(len(labels) == 2409)
    print("radius-seven decoder", len(labels))
    baseline = set(source["cover"]())
    for _, b in rules[2:]:
        check(not any(w.startswith(b) for w in baseline))
    print("Nine outputs absent in ordinary variants")


def raw(w):
    # Acyclic graph over arbitrary disjoint choices, spacing ignored.
    arcs = [{} for _ in range(len(w)+1)]
    topo = []
    for i, c in enumerate(w):
        topo.append(i)
        arcs[i][c] = [i+1]
        for a,b in rules:
            if not w.startswith(a,i):
                continue
            j = i
            for x in b[:-1]:
                arcs[j].setdefault(x,[]).append(len(arcs))
                topo.append(len(arcs))
                j = len(arcs)
                arcs.append({})
            arcs[j].setdefault(b[-1],[]).append(i+len(a))
    topo.append(len(w))
    # reach[i][j] records attainable path lengths 0 to 44.
    # bound[i][j] bounds equal continuation along paths p positions apart.
    bitmask = (1 << 45)-1
    reach = [{} for _ in topo]
    bound = [{} for _ in topo]

    def paths(v, j, p, s, m):
        # Force the first p edges to end at j, then repeat their labels.
        if len(s) == m:
            yield s
            return
        for c, A in arcs[v].items():
            if len(s) >= p and c != s[-p]:
                continue
            for a in A:
                if len(s)<p and not ((reach[a].get(j,0) >> (p-len(s)-1)) & 1):
                    continue
                yield from paths(a, j, p, s+c, m)

    for i in reversed(topo):
        reach[i][i] = 1
        for A in arcs[i].values():
            for a in A:
                for j, bits in reach[a].items():
                    mask = (bits << 1) & bitmask
                    if mask:
                        reach[i][j] = reach[i].get(j,0) | mask
        for j, mask in reach[i].items():
            if i == j:
                continue
            length = 0
            for c, A in arcs[i].items():
                for a in A:
                    for b in arcs[j].get(c, []):
                        length = max(length, 1 + bound[a].get(b,0))
            if length:
                bound[i][j] = length
            mask &= (1 << (2*length//3 + 1))-1
            while mask:
                p = (mask & -mask).bit_length()-1
                mask -= 1 << p
                for m in ((5*p+1)//2, (5*p+1)//2+1):
                    for word in paths(i,j,p,"",m):
                        yield p, word

def inverse(s):
    return s[::-1].swapcase()


def check_moves():
    candidates = sorted({pair for w in inputs() for pair in raw(w)})
    check(len(candidates) == 14)
    print("before spacing", len(candidates), candidates)
    # A true interval of length <=15 can meet at most one charged tile.
    check(all(len(s) <= 15 for p,s in candidates))
    by_length = {}
    for p,s in candidates:
        check(len(s) in ((5*p+1)//2, (5*p+1)//2+1))
        by_length.setdefault(len(s), {}).setdefault(s, []).append(p)
    seen = set()
    for w in windows():
        for n, tests in by_length.items():
            for v, _, trace in local(w, n):
                if v not in tests:
                    continue
                p, = tests[v]
                check(len(v) == (5*p+1)//2)
                atoms = tuple(k for k,off in trace)
                # Reconstruct the entire touched output including its two overhangs.
                whole = "".join(rules[k][1] if isinstance(k,int) else k for k in atoms)
                offset = trace[0][1]
                end = offset + len(v)
                check(whole[offset:end] == v)
                check(all(off == 0 for k,off in trace[1:]))
                after = whole[:offset] + inverse((v[:p]*5)[len(v):]) + whole[end:]
                seen.add((atoms, v, after))
    print('Local traces after imposing spacing',len(seen))
    return seen


check_decoder()
to = [b for a,b in rules]
check(check_moves() == {
    (tuple(T), T, to[0]),
    ((0,), to[0], T),
    (tuple(L), L, to[1]),
    ((2,), "XXX", "xx"), ((3,), "YYY", "yy"),
    ((4,), "xxx", to[1]), ((5,), "xxx", to[1]),
    (tuple(F[:-8])+(4,), T, to[6]), ((6,), to[0], F[:-8]+to[4]),
    (tuple(G[:-8])+(4,), G[:-8]+"xx", to[8]),
    ((7,), "yxyxy", to[8]), ((8,), "XYXYX", to[7]),
    ((9,), to[9], L[1:]), ((10,), to[10], L[:-1]),
})


# A nearby pair of increases creates a new tie. The example occurs
# at zero-based offset 740 in the level-six block.
s = 'a'
for _ in range(3):
    s = ''.join(images[c] for c in s)
check(source['blocks'](s)[740:740+len(G)] == G)
v = G[:-len(L)] + to[1]
check(v == 'yxxyxyxxyxyXXYXXYX')
v = v[:1] + 'XXX' + v[3:]
v = v[:7] + 'XXX' + v[9:]
check(v == 'yXXXyxyXXXyxyXXYXXYX')
prefix = v[:15]
check(prefix == (v[:6]*5)[:15])
turned = inverse((v[:6]*5)[15:]) + v[15:]
check(turned == 'XYxxxYXYxxxYXYxYXXYX')
print("Two close increases", v, "allow the period-six tie", turned)
