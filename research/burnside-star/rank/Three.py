"""codex-8e3d · #252. Two unbounded fifth powers fail modulo reversible and invisible powers.

Run alongside Cut.py using Python 3.10+ and assertions. All scalars are in F5.
"""
from itertools import combinations, combinations_with_replacement, product
from math import comb

from Cut import image, J2
from StarFamily import L

F = range(5)
ACTIONS = [('a', 'b' + 'a'*i) for i in F] + [
    ('b', 'a'), ('baa', 'a'), ('baaa', 'a'),
    ('baa', 'abaabaa'), ('abaabaa', 'baa'), ('baa', 'AABA'), ('baa', 'abaa')]
RECT = ['a'*i + 'b'*j + 'A'*i + 'B'*j for i, j in product(range(1, 5), repeat=2)]
W = [RECT[i] for i in (0, 1, 2, 4, 5, 8)]
SLOPES = ['a'] + ['a'*i + 'b' for i in F]


def inv(w):
    return w[::-1].swapcase()


def sub(v, w, k=1):
    return tuple((x-k*y) % 5 for x, y in zip(v, w, strict=True))


def scale(v, k):
    return tuple(k*x % 5 for x in v)


class Basis(dict):
    def reduce_row(self, v):
        for i in range(len(v)):
            if v[i]:
                if i not in self:
                    return i, v
                v = sub(v, self[i], v[i])
        return len(v), v

    def add(self, v):
        i, v = self.reduce_row(v)
        if i < len(v):
            self[i] = scale(v, pow(v[i], -1, 5))
            return i
        return None


def solve(rows, n):
    # Unique solution, checked by rank and consistency.
    b = Basis()
    for r in rows:
        assert len(r) == n + 1
        b.add(r)
    assert set(b) == set(range(n))
    sol = [0]*n
    for i in reversed(range(n)):
        sol[i] = (b[i][-1]-sum(x*y for x, y in zip(b[i], sol))) % 5
    return tuple(sol)


def spelling(coeffs):
    return ''.join(w*i if i <= 2 else inv(w)*(5-i)
                   for i, w in zip(coeffs, W, strict=True))


def action(w):
    # List of blocks (positive displacement u, exponents H, translations T).
    # At index i the map acts on the input from i-u.
    for a, b in ACTIONS:
        tab = {'a': a, 'b': b, 'A': inv(a), 'B': inv(b)}
        ans = image(''.join(tab[c] for c in w))
        u = -ans[0][0] % 5
        assert all((u + sh) % 5 == 0 for sh, h, v in ans)
        H = tuple(h for sh, h, v in ans)
        T = [tuple(sum(comb(j, k)*v[j] for j in range(k, 4)) % 5 for k in range(4))
             for sh, h, v in ans]
        yield u, H, T


def translations(w):
    for u, h, t in action(w):
        assert u == 0 and not any(h)
        yield t


def leading(w):
    c, d = [], []
    for t in translations(w):
        assert all(r[:3] == (0, 0, t[0][2]) for r in t)
        c.append(t[0][2])
        d.append(tuple(r[3] for r in t))
    return tuple(c), d


JETS = [list(action(w)) for w in W]


def difference(d, u):
    return tuple((d[i]-d[(i-u) % 5]) % 5 for i in F)


def moments(v):
    return tuple(sum(i**j*v[i] for i in F) % 5 for j in (1, 2))


def slope_test(C, D):
    # r normalized to one of SLOPES. Its H differs from the displayed word
    # by the H of a product of rectangles on the left. The first and second
    # moments of the difference are A times the moments for RECT[0].
    M = {}
    for z in range(len(ACTIONS)):
        for (i, j), w in zip(product(range(1, 5), repeat=2), RECT):
            assert moments(list(action(w))[z][1]) == scale(moments(JETS[0][z][1]), i*j)
        for w in SLOPES:
            u, h, _ = list(action(w))[z]
            for a in F:
                H = sub(h, JETS[0][z][1], -a)
                options = set()
                for c in F:
                    if u == 0:
                        if c == 0:
                            options.add((0, 0, 0))
                        continue
                    # cH_i = d_i-d_{i-u}. Recover sum d_i and sum i d_i.
                    m1, m2 = moments(scale(H, c))
                    s = -m1 * pow(u, -1, 5) % 5
                    t = -(m2+u*u*s) * pow(2*u, -1, 5) % 5
                    options.add((c, s, t))
                M[z, w, a] = options
    good = set()
    for v, w in combinations_with_replacement(SLOPES, 2):
        for a, b in product(F, repeat=2):
            for z in range(len(ACTIONS)):
                target = (C[z], sum(D[z]) % 5, moments(D[z])[0])
                if not any(sub(target, row) in M[z, w, b] for row in M[z, v, a]):
                    break
            else:
                good.add((v, w, a, b))
    assert good == {('b', 'b', a, b) for a, b in product(F, repeat=2) if a != b}
    print('Slope/area pairs surviving:', len(good), 'ordered distinct areas on b.')


def fit(C, D):
    # In each action let C=c1+c2, B=A1*c1+A2*c2. Compute B from the
    # second moment. Write r_j (normalized) as W^(X+A_j*Y) b in the
    # shift/linear quotient. Distinct A_j make this parameterization free.
    B, eq = [], []
    for z, (u, h, _) in enumerate(action('b')):
        delta = sub(difference(D[z], u), h, C[z])
        cols = [jet[z][1] for jet in JETS]
        f = moments(cols[0])[1]
        assert f
        B.append(moments(delta)[1] * pow(f, -1, 5) % 5)
        for i, row in enumerate(zip(*cols)):
            eq.append(scale(row, C[z]) + scale(row, B[z]) + (delta[i],))
    assert all(tuple(B) != scale(C, k) for k in F)
    sol = solve(eq, 12)
    return tuple(B), [spelling(sub(sol[:6], sol[6:], -a)) + 'b' for a in F]


def truncated(w, width=3):
    # Translation vector modulo epsilon^width for a word of trivial linear image.
    return tuple(x for t in translations(w) for r in t for x in r[:width])


def matrix(w):
    return [(5*z + (i-u) % 5, h[i]) for z, (u, h, _) in enumerate(action(w)) for i in F]


def apply(L, v, width=3):
    # Permute indices and multiply by (1+epsilon)^h modulo epsilon^width.
    return tuple(sum(comb(h, k-j)*v[width*i+j] for j in range(k+1)) % 5
                 for i, h in L for k in range(width))


def kernel(width=3):
    # For D=C5*C5, ker(exp mod 5) is generated by the 16 rectangles.
    # The linear quotient there is elementary abelian, freely spanned by W.
    # Reduce the other ten to W. Include fifths, commutators and conjugates.
    T = Basis()
    cols = list(zip(*(tuple(h for i, h in matrix(w)) for w in W)))
    for w in RECT:
        rhs = [h for i, h in matrix(w)]
        v = solve((row + (t,) for row, t in zip(cols, rhs, strict=True)), 6)
        T.add(truncated(w + inv(spelling(v)), width))
    for w in W:
        T.add(truncated(w*5, width))
    for w, v in combinations(W, 2):
        T.add(truncated(w+v+inv(w)+inv(v), width))
    gens = [matrix('a'), matrix('b')]
    todo = list(T)
    for i in todo:
        for L in gens:
            k = T.add(apply(L, T[i], width))
            if k is not None:
                todo.append(k)
    assert len(T) == {3: 25, 4: 64}[width]
    print(f'Translation kernel dimension modulo epsilon^{width}:', len(T))
    return T


def norm_plane(q, T):
    L = matrix(q)
    K = Basis()
    for v in T.values():
        u = v
        for _ in range(4):
            u = sub(apply(L, u), v, -1)
        assert not any(u[::3]) and not any(u[1::3])
        assert all(u[i+2:i+15:3] == (u[i+2],)*5 for i in range(0, len(u), 15))
        K.add(u[2::15])
    assert len(K) == 2
    return K


def check(target, T):
    C, D = leading(target)
    slope_test(C, D)
    B, words = fit(C, D)
    print('Leading vector and weighted area:', ''.join(map(str, C)), ''.join(map(str, B)))
    # A nonzero leading vector proportional to C implies direction b.
    for w in SLOPES:
        zero_shifts = [z for z, (u, _, _) in enumerate(action(w)) if u == 0]
        assert all(C[z] == 0 for z in zero_shifts) == (w == 'b')
    hits = set()
    for a, q in enumerate(words):
        K = norm_plane(q, T)
        base = leading(q*5)[0]
        for b in F:
            if b == a:
                continue
            c = scale(sub(B, C, b), pow(a-b, -1, 5))
            for s in range(1, 5):
                if not any(K.reduce_row(sub(c, base, s))[1]):
                    hits.add((a, b, s))
    print('Individual hits (area, other area, exponent scalar):', sorted(hits))
    if target == J2:
        assert hits == {(1, 0, 4), (1, 2, 3), (1, 3, 2)}
    else:
        assert hits == {(0, 1, 3), (0, 2, 2), (0, 4, 4),
                        (3, 0, 2), (3, 1, 2), (3, 2, 2), (3, 4, 2)}
    assert not any((b, a, t) in hits for a, b, s in hits for t in range(1, 5))
    print('No two fifth powers can give the target in this finite image.')


def sharp():
    T = kernel(4)
    _, words = fit(*leading(J2))
    z = RECT[0]+RECT[12]
    remainder = truncated(J2, 4)
    K = Basis()
    for word, scalar, rank in ((words[1], 1, 9), (inv(z)+words[2], 1, 11),
                               (inv(z)+words[3], 2, 13)):
        remainder = sub(remainder, truncated(word*5, 4), scalar)
        L = matrix(word)
        for v in T.values():
            u = v
            for _ in range(4):
                u = sub(apply(L, u, 4), v, -1)
            K.add(u)
        assert len(K) == rank
    assert len(remainder) == 240 and not any(K.reduce_row(remainder)[1])
    print("Three fifth powers suffice for J2 in the twelve-action image.")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    kernel_rows = kernel()
    for word in (J2, L):
        print('Testing', word)
        check(word, kernel_rows)
    sharp()
