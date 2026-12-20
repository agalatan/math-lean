"""Finite checks for the exponent-five morphisms in Counterexamples.md. Python 3."""
from itertools import product


def check(ok, *data):
    if not ok:
        raise AssertionError(data)


def inv(w):
    return w[::-1].swapcase()


def reduced(w):
    return all(x != y.swapcase() for x, y in zip(w, w[1:]))


def forbidden(w, overlap):
    # A cube has length 3p and period p. An overlap has length 2p+1.
    for p in range(1, len(w)//2+1):
        m = p+1 if overlap else 2*p
        if p+m > len(w):
            break
        for i in range(len(w)-p-m+1):
            if w[i:i+m] == w[i+p:i+p+m]:
                return (i, p)
    return None


def signed():
    # Write P^5=R U V and Q^5=R W Z. Then U^-1 W = V Z^-1.
    P, Q = 'abAB', 'abABab'
    R = Q
    U, V = P[2:]+P+'a', 'bAB'+P
    W = Z = Q*2
    check(P*5 == R+U+V and Q*5 == R+W+Z)
    return inv(U)+W, V+inv(Z)


def positive():
    # A S = (ab)^5, B T = (abaabbaab)^5.
    A, S = 'ababa', 'babab'
    D = 'abaabbaab'
    B, T = D*2+'a', D[1:]+D*2
    check(A+S == 'ab'*5 and B+T == D*5)
    X, Y = B+A+B+A+B, S+T+S+T+S
    check(X+A+B+A+B+A == (B+A)*5)
    return X+'baab', Y+'baab'


def test(h, overlap=False):
    L = len(h[0])
    check(len(h[1]) == L and h[0][0] != h[1][0])
    if overlap:
        check(h[0][-1] != h[1][-1])
    for X, Y, Z in product(h, repeat=3):
        check(Z not in (X+Y)[1:-1], 'alignment', X, Y, Z)
    counts = []
    for k in range(1, 6 if overlap else 8):
        count = 0
        for t in product((0, 1), repeat=k):
            if forbidden(t, overlap) is not None:
                continue
            count += 1
            w = ''.join(h[c] for c in t)
            check(reduced(w), 'free cancellation', t, w)
            bad = forbidden(w, overlap)
            check(bad is None, 'repetition', t, w, bad)
        counts.append(count)
    print(L, 'overlap-free' if overlap else 'cube-free', counts)


def main():
    H, K = signed(), positive()
    F = ('abaab', 'babba')
    for h in (H, K, F):
        print('Images', *h)
        test(h)
    test(H, True)
    for h in (H, K):
        g = tuple(''.join(h[int(c == 'b')] for c in t) for t in F)
        check(g[0] != g[1] and len(g[0]) == len(g[1]) == 5*len(h[0]))
        print('Identity block length', len(g[0]))


if __name__ == '__main__':
    main()
