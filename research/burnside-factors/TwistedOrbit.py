# research/burnside-factors/TwistedOrbit.py
"""codex-2127. Fold with proofs, then replay each output without the graph."""
from Lines import conj, inv, power, replay
from RusFixed import free
from LawTuples import cell

if not __debug__:
    raise RuntimeError("Enable assertions")

J = "aabABABaBBabAbABababABBABaBabAABabbabAbbAB"
S = "ABAA BAA Abab baba AAB bbAB bAba bAA BAb ABAB AbA a BaaB".split()
d = cell(0)


def phi(w):
    return "".join(dict(a="BaB", b="b", A="bAb", B="B")[t] for t in w)


def delta(s):
    return s + d + inv(phi(s)) + inv(d)


def letter(i, sign):
    return power("bcdef"[i % 5], sign)


def collect(w):
    h = 0
    stack = ""
    for t in w:
        if t in "aA":
            h += 1 if t == "A" else -1
        else:
            assert t in "bB"
            stack = free(stack + letter(h, 1 if t == "b" else -1))
            if stack and stack.endswith(stack[-1]*3):
                stack = stack[:-3] + inv(stack[-1])*2
    assert h % 5 == 0
    return stack


def lift(w):
    return "".join(conj("b" if t.islower() else "B",
                        "a"*"bcdef".index(t.lower())) for t in w)


def shift(t, j):
    i = "bcdef".index(t.lower())
    return letter(i+j, 1 if t.islower() else -1)


def norm(w, step):
    return "".join(shift(t,j*step) for j in range(5) for t in w)


def rev(proof):
    return [-k for k in reversed(proof)]


def fold(loops, *, free_targets=None):
    # A proof from i to j spells path[i] path[j]^-1.
    # An edge i --t--> j carries path[i] t path[j]^-1.
    parent, path, proof, edges = [], [], [], []
    steps = []

    def node(w):
        i = len(path)
        path.append(w)
        parent.append(i)
        proof.append([])
        return i

    def find(i):
        p = []
        while parent[i] != i:
            p += proof[i]
            i = parent[i]
        return i, p

    def merge(i, j, p):
        a, u = find(i)
        b, v = find(j)
        if a == b:
            return False
        q = rev(u) + p + v
        if a < b:
            a, b, q = b, a, rev(q)
        steps.append((path[a]+inv(path[b]),q))
        parent[a], proof[a] = b, [len(loops)+len(steps)]
        return True

    node("")
    for k, w in enumerate(loops, 1):
        i = 0
        for t in w:
            j = node(path[i]+t)
            edges.extend([(i,t,j,[]), (j,inv(t),i,[])])
            i = j
        merge(i, 0, [k])

    while True:
        graph = {}
        for i, t, j, label in edges:
            a, u = find(i)
            b, v = find(j)
            p = rev(u) + label + v
            if (a,t) in graph:
                h, q = graph[a,t]
                if merge(b, h, rev(p)+q):
                    break
            graph[a,t] = b, p
        else:
            if free_targets is not None:
                # Pure free subgroup membership, without extra norm relations.
                return steps, [graph[0,t][1] for t in free_targets]

            def extend():
                for (i,t) in graph:
                    for tail in ["", *"bcdefBCDEF"]:
                        if inv(t) == tail:
                            continue
                        w = t+tail
                        for k in range(5):
                            rel = norm(w,k)
                            h, q, j = i, [], i
                            for a, s in enumerate(rel):
                                if (h,s) not in graph:
                                    break
                                h, p = graph[h,s]
                                q += p
                            else:
                                if i != h:
                                    steps.append((path[h],w,k))
                                    assert merge(i,h,q+[-len(loops)-len(steps)])
                                    return True
                                continue
                            r = []
                            for z in inv(rel[a+1:]):
                                if (j,z) not in graph:
                                    break
                                j, p = graph[j,z]
                                r += p
                            else:
                                steps.append((path[i],w,k))
                                lab = rev(q)+[len(loops)+len(steps)]+r
                                edges.extend([(h,s,j,lab),(j,inv(s),h,rev(lab))])
                                return True
                return False
            if not extend():
                return steps, [graph[0,t][1] for t in "bcdef"]
        # Rebuild after each coincidence.


def check():
    assert len(S) == 13 and max(map(len, S)) == 4
    replay("".join(cell(i) for i in range(5)), J)
    for i in range(5):
        replay(phi(cell(i)), cell((i+1) % 5))
    seeds = [J] + [delta(s) for s in S]
    loops = list(map(collect,seeds))
    for w, seed in zip(loops,seeds):
        replay(lift(w),seed)
    steps, proofs = fold(loops)

    def evaluate(p):
        assert all(1 <= abs(k) <= len(loops) for k in p)
        return free("".join(power(loops[abs(k)-1],1 if k>0 else -1) for k in p))

    counts = [0]*5
    for step in steps:
        if len(step) == 2:
            target, p = step
            assert evaluate(p) == free(target)
            loops.append(free(target))
        else:
            h, t, k = step
            counts[k] += 1
            w = norm(t,k)
            root = lift(t) + power("a",-k)
            replay(lift(w),root*5)
            loops.append(h+w+inv(h))
    assert len(steps) == 140 and counts == [3, 3, 0, 3, 2]
    assert len(proofs) == 5
    for t, p in zip("bcdef",proofs):
        assert evaluate(p) == t
    print(len(S),len(steps),counts)


if __name__ == "__main__":
    check()
