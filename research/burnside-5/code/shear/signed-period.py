"""codex-8e3d, #742. Boundary checks for adjacent signed periods."""
from fractions import Fraction
from itertools import product

if not __debug__:
    raise RuntimeError("Enable assertions")

J = 'aabABABaBBabAbABababABBABaBabAABabbabAbbAB'
control = 'aabAABaBBabAbbABababABABaBabAbABabbabABBAB'
assert len(J) == len(control) == 42


def inv(w):
    return w[::-1].swapcase()


def bound(w, i, p, sign=1):
    """Longest segment of period p starting at i in direction sign."""
    return p + next(j for j in range(42)
                    if w[(i+sign*j) % 42] != w[(i+sign*(j+p)) % 42])


for w in (J, control):
    assert all(c != d.swapcase() for c, d in zip(w, w[1:]+w[:1]))
    B = [max(bound(w, i, p) for i in range(42)) for p in range(1, 42)]
    assert max(n-p for p, n in enumerate(B, 1)) == 5
    assert [p for p, n in enumerate(B, 1) if n >= 2*p] == [1, 2]
    assert all(n <= 2*p for p, n in enumerate(B, 1))
    print("Cyclic critical exponent 2, squares at periods 1 and 2")


def periodic(w, p):
    return w[p:] == w[:-p]


def forced(out, p, j):
    # Read a face toward the vertex along the common arm, then away
    # along out. When out covers p letters, periodicity fixes the arm.
    block = inv(out[:p])
    return (block*(1+j//p))[:j]


def high_cost(w, m):
    """One exterior corner. Return every compatible triple of cost >= 5/2."""
    for p, q in product((m, m+1), repeat=2):
        cap = p-1 if p == q else (1 if m == 1 else m+1)
        for i in range(42):
            left = bound(w, i-1, p, -1)
            right = bound(w, i, q)
            for j in range(1, cap+1):
                for l in range(1, left+1):
                    for r in range(1, right+1):
                        if (l+j)*q + (r+j)*p < 5*p*q:
                            continue
                        x = inv(''.join(w[t % 42] for t in range(i-l, i)))
                        y = ''.join(w[t % 42] for t in range(i, i+r))
                        assert l >= p or r >= q
                        s = forced(x, p, j) if l >= p else forced(y, q, j)
                        if periodic(inv(s)+x, p) and periodic(inv(s)+y, q):
                            yield i, p, q, l, r, j


for m in range(1, 11):
    cases = list(high_cost(J, m))
    if m == 2:
        assert len(cases) == 6
        for i, p, q, l, r, j in cases:
            assert j == 3 and sorted([(p, l), (q, r)]) == [(2, 4), (3, 2)]
            assert Fraction(l+j, 2*p) + Fraction(r+j, 2*q) == Fraction(31, 12)
    else:
        assert not cases
    print(m, "high-cost slit cases", cases)

starts = {i for i in range(42) if bound(J, i, 2) == 4}
assert starts == {3, 11, 16, 24}
assert not any((i+6) % 42 in starts for i in starts)
print("Control J1 at m=2", list(high_cost(control, 2)))
