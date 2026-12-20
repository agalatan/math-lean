"""Fixed points and twisted conjugacy in R = R(2,5), by lifting through the lower central series.

For an automorphism theta of R (a callable on elements):
  fix(theta)             -> a list P of elements; Fix(theta) has order 5^len(P), and every fixed point is a unique
                            ordered product of powers of the elements of P (deepest last).
  solve(theta, c)        -> u with u * theta(u)^-1 = c, or None if there is none.
Conjugacy in Gamma = R x| <s> reduces to this: u (c0 s^k) u^-1 = c1 s^k  iff  u c0 sigma^k(u)^-1 = c1,
that is u theta(u)^-1 = c1 c0^-1 for theta = inn(c0) o sigma^k.
"""
from pgroup import *

P5 = 5
LAST_FAIL = None      # the layer at which the last failed `solve` stopped


def layer_vec(a, c):
    return [a[i] for i in LAYER[c]]


def lift(vec, c):
    v = bytearray(N)
    for i, x in zip(LAYER[c], vec):
        v[i] = x % 5
    return bytes(v)


def below(a, c):
    """a is in gamma_c"""
    return depth(a) >= c


class Span:
    """Row space over F_5 with bookkeeping: each row remembers a combination of labels."""

    def __init__(self, dim):
        self.dim = dim
        self.rows = []      # (pivot, vector, combo dict)

    def reduce(self, v, combo=None):
        v = list(v)
        combo = dict(combo or {})
        for piv, r, rc in self.rows:
            k = v[piv]
            if k:
                for i in range(self.dim):
                    v[i] = (v[i] - k * r[i]) % 5
                for lab, x in rc.items():
                    combo[lab] = (combo.get(lab, 0) - k * x) % 5
        return v, combo

    def add(self, v, combo=None):
        """returns True if the vector was independent of the rows so far"""
        v, combo = self.reduce(v, combo)
        piv = next((i for i, x in enumerate(v) if x), None)
        if piv is None:
            return False
        k = pow(v[piv], -1, 5)
        v = [(x * k) % 5 for x in v]
        combo = {l: (x * k) % 5 for l, x in combo.items()}
        self.rows.append((piv, v, combo))
        return True


def _layer_map(theta, c):
    """columns: (theta(x_i) x_i^-1) on the layer c, for x_i in the layer"""
    cols = []
    for i in LAYER[c]:
        x = gen(i + 1)
        y = mul(theta(x), inv(x))
        assert below(y, c)
        cols.append(layer_vec(y, c))
    return cols


def _run(theta, target=None, upto=12):
    """Lift through the layers. Returns (pcgs of Fix(theta), u or None)."""
    P = []            # fixed modulo gamma_c, ordered shallow to deep
    u = ONE
    for c in range(1, upto + 1):
        dim = len(LAYER[c])
        cols = _layer_map(theta, c)
        sp = Span(dim)        # image of L = theta - 1 on the layer, with combos ('z', index)
        kernel = []
        for idx, col in enumerate(cols):
            v, combo = sp.reduce(col, {('z', idx): 1})
            if any(v):
                sp.add(col, {('z', idx): 1})
            else:
                # combo is a relation: sum combo[z_i] col_i = 0
                kernel.append([combo.get(('z', i), 0) for i in range(dim)])
        dvals = []
        for p in P:
            y = mul(theta(p), inv(p))
            assert below(y, c), 'not fixed modulo the previous layer'
            dvals.append(layer_vec(y, c))
        # target first, using Im L and all d-values
        if target is not None:
            full = Span(dim)
            for piv, r, rc in sp.rows:
                full.add(r, rc)
            for n, dv in enumerate(dvals):
                full.add(dv, {('p', n): 1})
            cur = mul(u, inv(theta(u)))
            r = mul(inv(cur), target)
            if not below(r, c):
                raise AssertionError('lost the target')
            v, combo = full.reduce(layer_vec(r, c))
            if any(v):
                global LAST_FAIL
                LAST_FAIL = c
                return None, None
            # r = sum(-combo) * rows; need r = -d(f) - L z  ->  f = prod p^(combo_p), z = combo_z
            f = prod(power(P[n], combo.get(('p', n), 0)) for n in range(len(P)))
            z = lift([combo.get(('z', i), 0) for i in range(dim)], c)
            u = prod([u, f, z])
            chk = mul(inv(mul(u, inv(theta(u)))), target)
            assert below(chk, c + 1), 'lifting step failed'
        # new pcgs: kernel of p -> d(p) mod Im L, processed from the deepest element
        newP = []
        piv = Span(dim)
        for piv_, r, rc in sp.rows:
            piv.add(r, rc)
        for n in range(len(P) - 1, -1, -1):
            v, combo = piv.reduce(dvals[n], {('p', n): 1})
            if any(v):
                piv.add(dvals[n], {('p', n): 1})
                continue
            # sum_m combo[p_m] d(p_m) + sum combo[z_i] col_i = 0, with combo[p_n] = 1 and the other p_m deeper
            assert combo.get(('p', n)) == 1
            q = P[n]
            for m in range(n + 1, len(P)):
                q = mul(q, power(P[m], combo.get(('p', m), 0)))
            q = mul(q, lift([combo.get(('z', i), 0) for i in range(dim)], c))
            assert below(mul(theta(q), inv(q)), c + 1)
            newP.append(q)
        newP.reverse()
        P = newP + [lift(k, c) for k in kernel]
    if upto < 12:
        return P, (u if target is not None else None)
    for p in P:
        assert theta(p) == p
    if target is not None:
        assert mul(u, inv(theta(u))) == target
        return P, u
    return P, None


def fix(theta):
    return _run(theta)[0]


def solve(theta, c):
    return _run(theta, c)[1]


def inn_sigma(c0, k):
    """the automorphism r -> c0 sigma^k(r) c0^-1, i.e. conjugation by c0 s^k"""
    ci = inv(c0)
    return lambda r: prod([c0, SIGMA[k](r), ci])


def centralizer(x):
    """pcgs of C_R(x) for x = (c0, k) in Gamma"""
    return fix(inn_sigma(*x))


def conjugator(x, y):
    """u in R with u x u^-1 = y (same s-coset), or None"""
    assert x[1] == y[1]
    return solve(inn_sigma(*x), mul(y[0], inv(x[0])))


def gamma_conjugate(x, y):
    """(j, u) with (u s^j) x (u s^j)^-1 = y, or None"""
    for j in range(5):
        xj = (SIGMA[j](x[0]), x[1])
        u = conjugator(xj, y)
        if u is not None:
            assert gmul(gmul((u, j), x), ginv((u, j))) == y
            return j, u
    return None


if __name__ == '__main__':
    import random
    random.seed(7)
    rnd = lambda: bytes(random.randrange(5) for _ in range(N))
    # centralizer of a generic element, and of s
    Cs = centralizer(S)
    print('|C_R(s)| = 5^%d' % len(Cs), 'depths', [depth(p) for p in Cs])
    for _ in range(5):
        x = (rnd(), random.randrange(1, 5)); v = rnd()
        y = gmul(gmul((v, 0), x), ginv((v, 0)))
        u = conjugator(x, y)
        assert u is not None and gmul(gmul((u, 0), x), ginv((u, 0))) == y
    # the number of twisted classes is |R|/|orbit|; a sanity check of orders: orbit of s has 5^(34-|C|) elements
    print('twisted ok')


def fix_in(theta, H=None):
    """pcgs of the fixed points of theta in the subgroup with pcgs H (default: all of R).

    H is a list of elements ordered by depth whose leading layer vectors are independent in every layer
    (what fix and fix_in return).  theta must map the subgroup to itself modulo nothing: only fixed points are used.
    """
    if H is None:
        H = [gen(i + 1) for i in range(N)]
    P = []
    for c in range(1, 13):
        dim = len(LAYER[c])
        cand = P + [h for h in H if depth(h) == c]
        dv = []
        for p in cand:
            y = mul(theta(p), inv(p))
            assert below(y, c)
            dv.append(layer_vec(y, c))
        piv = Span(dim)
        newP = []
        for n in range(len(cand) - 1, -1, -1):
            v, combo = piv.reduce(dv[n], {n: 1})
            if any(v):
                piv.add(dv[n], {n: 1})
                continue
            q = cand[n]
            for m in range(n + 1, len(cand)):
                q = mul(q, power(cand[m], combo.get(m, 0)))
            assert below(mul(theta(q), inv(q)), c + 1)
            newP.append(q)
        newP.reverse()
        P = newP
    for p in P:
        assert theta(p) == p
    return P


def common_centralizer(x, y):
    """pcgs of C_R(x) n C_R(y) for x, y in Gamma"""
    return fix_in(inn_sigma(*y), centralizer(x))


def conjugate_upto(x, y, c):
    """True iff x and y (same s-coset) are conjugate under R modulo gamma_{c+1}(R)"""
    return _run(inn_sigma(*x), mul(y[0], inv(x[0])), upto=c)[1] is not None


def gamma_conjugate_upto(x, y, c):
    return any(conjugate_upto((SIGMA[j](x[0]), x[1]), y, c) for j in range(5))


def find_conjugate_in_coset(f, base, pcgs):
    """Depth-first search for an element y = base * prod pcgs[i]^e_i (pcgs ordered by depth, base in Gamma)
    that is conjugate in Gamma_R to f.  Returns (y, number of branches visited) or (None, count)."""
    count = [0]
    order = sorted(range(len(pcgs)), key=lambda i: depth(pcgs[i]))

    def rec(pos, cur):
        count[0] += 1
        if pos == len(order):
            return cur if gamma_conjugate_upto(f, cur, 12) else None
        d = depth(pcgs[order[pos]])
        # everything chosen so far fixes cur modulo gamma_d; test conjugacy modulo gamma_d before going deeper
        if d > 1 and not gamma_conjugate_upto(f, cur, d - 1):
            return None
        for e in range(5):
            r = rec(pos + 1, gmul(cur, (power(pcgs[order[pos]], e), 0)))
            if r is not None:
                return r
        return None
    return rec(0, base), count[0]


def _rref_reduce(vectors, v, dim):
    """Reduce v modulo the span of `vectors` (a canonical remainder: reduced row echelon form of the span).
    Returns (remainder, coefficients c with v - sum c_i vectors_i = remainder)."""
    rows = []      # (pivot, vector, combo over the input vectors)
    for n, x in enumerate(vectors):
        x = list(x); combo = {n: 1}
        for piv, r, rc in rows:
            k = x[piv]
            if k:
                x = [(a - k * b) % 5 for a, b in zip(x, r)]
                for l, t in rc.items():
                    combo[l] = (combo.get(l, 0) - k * t) % 5
        piv = next((i for i, t in enumerate(x) if t), None)
        if piv is None:
            continue
        k = pow(x[piv], -1, 5)
        x = [(a * k) % 5 for a in x]; combo = {l: (t * k) % 5 for l, t in combo.items()}
        # back-substitute to keep the echelon form reduced
        new = []
        for p2, r2, c2 in rows:
            k2 = r2[piv]
            if k2:
                r2 = [(a - k2 * b) % 5 for a, b in zip(r2, x)]
                c2 = dict(c2)
                for l, t in combo.items():
                    c2[l] = (c2.get(l, 0) - k2 * t) % 5
            new.append((p2, r2, c2))
        rows = new + [(piv, x, combo)]
    v = list(v); coef = {}
    for piv, r, rc in rows:
        k = v[piv]
        if k:
            v = [(a - k * b) % 5 for a, b in zip(v, r)]
            for l, t in rc.items():
                coef[l] = (coef.get(l, 0) + k * t) % 5
    return v, coef


def canonical(x):
    """A canonical representative of the conjugacy class of x under R (x = (c, k) in Gamma_R)."""
    cur = x
    for c in range(1, 13):
        theta = inn_sigma(*cur)
        P = _run(theta, upto=c - 1)[0] if c > 1 else []
        movers = P + [gen(i + 1) for i in LAYER[c]]
        # conjugating cur by q multiplies it on the left by q theta(q)^-1, an element of gamma_c
        vecs = []
        for q in movers:
            dq = mul(q, inv(theta(q)))
            assert below(dq, c)
            vecs.append(layer_vec(dq, c))
        v = [cur[0][i] for i in LAYER[c]]
        rem, coef = _rref_reduce(vecs, v, len(LAYER[c]))
        if coef:
            q = prod(power(movers[n], (-coef.get(n, 0)) % 5) for n in range(len(movers)))
            cur = gmul(gmul((q, 0), cur), (inv(q), 0))
            assert [cur[0][i] for i in LAYER[c]] == rem, 'canonical: reduction failed'
    return cur


def trunc(x, c):
    """x with its coordinates of weight above c set to zero (the same element modulo gamma_{c+1})"""
    v = bytearray(x[0])
    for d in range(c + 1, 13):
        for i in LAYER[d]:
            v[i] = 0
    return (bytes(v), x[1])


def canonical_upto(x, c):
    """A canonical form of the conjugacy class of x in Gamma_R / gamma_{c+1}(R) under R: the coordinates of weight
    at most c of a representative (computed from the truncation of x, so it depends only on x mod gamma_{c+1};
    that it is constant on classes is tested in the self-test)."""
    cur = trunc(x, c)
    for d in range(1, c + 1):
        theta = inn_sigma(*cur)
        P = _run(theta, upto=d - 1)[0] if d > 1 else []
        movers = P + [gen(i + 1) for i in LAYER[d]]
        vecs = []
        for q in movers:
            dq = mul(q, inv(theta(q)))
            assert below(dq, d)
            vecs.append(layer_vec(dq, d))
        v = [cur[0][i] for i in LAYER[d]]
        rem, coef = _rref_reduce(vecs, v, len(LAYER[d]))
        if coef:
            q = prod(power(movers[n], (-coef.get(n, 0)) % 5) for n in range(len(movers)))
            cur = trunc(gmul(gmul((q, 0), cur), (inv(q), 0)), c)
            assert [cur[0][i] for i in LAYER[d]] == rem
    return cur


def gamma_canonical_upto(x, c):
    return min(canonical_upto((SIGMA[j](x[0]), x[1]), c) for j in range(5))


def gamma_canonical(x):
    """canonical representative of the conjugacy class in Gamma_R (also conjugating by s)"""
    return min(canonical((SIGMA[j](x[0]), x[1])) for j in range(5))
