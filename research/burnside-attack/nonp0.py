"""Direct quotients of G_L = <a, b | k^5, |k| <= L> inside A_n: pairs (a, b) of elements of order five that do
not generate a 5-group, and the largest L for which every word of length at most L has order 1 or 5.
usage: nonp0.py <n>"""
import sys, itertools
n = int(sys.argv[1])
ident = tuple(range(n))
mul = lambda p, q: tuple(p[i] for i in q)


def inv(p):
    r = [0] * n
    for i, x in enumerate(p):
        r[x] = i
    return tuple(r)


def o5(p):
    q = mul(p, p); q = mul(q, q)
    return mul(q, p) == ident


X = [p for p in itertools.permutations(range(n)) if p != ident and o5(p)]
reps = [tuple([1, 2, 3, 4, 0] + list(range(5, n)))]
if n >= 10:
    reps.append(tuple([1, 2, 3, 4, 0, 6, 7, 8, 9, 5] + list(range(10, n))))
best = {}
for a in reps:
    A = inv(a)
    for b in X:
        Bi = inv(b)
        if mul(a, b) == mul(b, a):
            continue
        g = {'a': a, 'A': A, 'b': b, 'B': Bi}
        # breadth first over reduced words; stop at the first word whose order is not 1 or 5
        level = [(ch, g[ch]) for ch in 'abAB']
        L = 1
        ok = True
        while ok and L < 12:
            nxt = []
            for w, p in level:
                for ch in 'abAB':
                    if ch.swapcase() == w[-1]:
                        continue
                    q = mul(p, g[ch])
                    if not o5(q):
                        ok = False
                        break
                    nxt.append((w + ch, q))
                if not ok:
                    break
            if ok:
                L += 1
                level = nxt
        best[L] = best.get(L, 0) + 1
print('A_%d: %d elements of order five; noncommuting pairs by the largest L with all words of length <= L of order 1 or 5:' % (n, len(X)))
for L in sorted(best):
    print('   L = %d: %d pairs' % (L, best[L]))
