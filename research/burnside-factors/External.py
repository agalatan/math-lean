"""codex-8e3d, #495. Right action in External.md. All entries modulo five."""

from itertools import product


def act(v, a, b):
    # x^a y^b. The last three coordinates transform contragrediently under y.
    u, w, z, p, q, r = v
    q += a*z
    r += a*w
    return tuple(i % 5 for i in (u, w+b*u, z+2*b*w+b*b*u, p-b*q+b*b*r, q-2*b*r, r))


def omega(v, w):
    return sum(v[i]*w[i+3] - v[i+3]*w[i] for i in range(3)) % 5


def rank(rows):
    pivots = {}
    for r in rows:
        for i, k in enumerate(r):
            if k and i not in pivots:
                pivots[i] = [v*pow(k, -1, 5) % 5 for v in r]
                break
            if k:
                r = [(u-k*v) % 5 for u, v in zip(r, pivots[i])]
    return len(pivots)


def times(v, M):
    return tuple(sum(u*w for u,w in zip(v,col)) % 5 for col in zip(*M))


def diff(v, M):
    return tuple((w-u) % 5 for w,u in zip(times(v,M),v))


def run():
    I = tuple(tuple(int(i == j) for i in range(6)) for j in range(6))
    for a,b in [(1,0),(0,1)]:
        for v,w in product(I,repeat=2):
            assert omega(act(v,a,b),act(w,a,b)) == omega(v,w)
    group = {I}
    todo = [I]
    while todo:
        M = todo.pop()
        for v in I:
            assert not any(diff(diff(diff(v,M),M),M))
        for a,b in [(1,0),(0,1)]:
            N = tuple(act(v,a,b) for v in M)
            if N not in group:
                group.add(N)
                todo.append(N)
    assert len(group) == 5**5
    d = I[0]
    assert act(d,1,0) == d
    assert rank([M[0] for M in group]) == 6
    assert omega(d,act(d,0,1)) == 0
    assert omega(d,act(act(d,0,1),1,-1)) == 2
    for a,b,c in product(range(5),repeat=3):
        value = omega(d,act(act(d,0,a),b,c))
        assert value == a*b*c*(c-a) % 5
    print(len(group), "symplectic operators with cubic difference zero.")
    print("Cyclic dimension 6, all 125 three-run values verified.")
    print("Orbit group and split extension orders:", 5**7, 5**7*len(group))


if __name__ == "__main__":
    run()
