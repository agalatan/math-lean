"""Finite witness in an explicit group 1+A of exponent five. Python 3.8+.

The only imports are from the standard library. The algebra is the positive
part of the noncommutative polynomial algebra truncated at degree nine over
F_5, with all five-factor symmetrizations set to zero.
"""
from collections import Counter, defaultdict
from itertools import combinations, product


def check(ok):
    if not ok:
        raise AssertionError("positive-word check failed")


def words(n):
    return ["".join(w) for w in product("xy", repeat=n)]


def quotient(n):
    # Collect every u * sum_{perms} m_1...m_5 * v in this degree.
    # A split into five nonempty parts is counted once per distinct ordered
    # list. Different lists giving the same word contribute with multiplicity.
    rows = defaultdict(Counter)
    for w in words(n):
        for i,j,k,l,m,o in combinations(range(n+1), 6):
            parts = tuple(sorted([w[i:j], w[j:k], w[k:l], w[l:m], w[m:o]]))
            rows[w[:i],parts,w[o:]][w] += 1
    pivots = {}
    for row in rows.values():
        v = {w:c % 5 for w,c in row.items() if c % 5}
        while v:
            lead = max(v)
            if lead not in pivots:
                z = pow(v[lead], -1, 5)
                pivots[lead] = {w:c*z % 5 for w,c in v.items()}
                break
            c = v[lead]
            for w,h in pivots[lead].items():
                v[w] = (v.get(w,0)-c*h) % 5
                if not v[w]:
                    del v[w]

    # Express every monomial as a linear combination of nonpivot columns.
    free = sorted(set(words(n))-set(pivots))
    basis = {w:{i:1} for i,w in enumerate(free)}
    for w in sorted(pivots):
        v = Counter()
        for u,c in pivots[w].items():
            if w != u:
                for i,h in basis[u].items():
                    v[i] = (v[i]-c*h) % 5
        basis[w] = {i:h for i,h in v.items() if h}

    # Directly check that every defining row maps to zero.
    for row in rows.values():
        total = Counter()
        for w,c in row.items():
            for i,h in basis[w].items():
                total[i] += c*h
        check(all(t % 5 == 0 for t in total.values()))
    return basis, free


def tables():
    basis = {"":{0:1}}
    free = [""]
    sizes = [1]
    for n in range(1,10):
        local,monomials = quotient(n)
        offset = len(free)
        basis.update({w:{j+offset:c for j,c in v.items()} for w,v in local.items()})
        free.extend(monomials)
        sizes.append(len(free))
    print("Cumulative dimensions including the unit", sizes)
    check(sizes[-2:] == [275,415])
    # Right multiplication by x or y as an algebra element.
    return {c:[basis.get(w+c,{}) for w in free] for c in "xy"}


def action(matrices, word):
    # Right multiplication by the group word minus the identity matrix.
    def column(i):
        v = {i:1}
        for c in word:
            u = v.copy()
            for k,t in v.items():
                for j,h in matrices[c][k].items():
                    u[j] = (u.get(j,0)+h*t) % 5
            v = u
        check(v.pop(i) == 1)
        return [(j,h) for j,h in v.items() if h]
    return [column(i) for i in range(len(matrices["x"]))]


def enumerate_words(actions, repetitions, maximum):
    # DFS. Test only powers ending at the newly appended letter.
    counts = Counter()
    seen = {}
    duplicates = []
    def visit(w,v):
        counts[len(w)] += 1
        key = bytes(v)
        if key in seen:
            duplicates.append((seen[key],w))
        else:
            seen[key] = w
        if len(w) == maximum:
            return
        for c,matrix in actions.items():
            s = w+c
            if any(s[-repetitions*i:] == s[-i:]*repetitions
                   for i in range(1, 1+len(s)//repetitions)):
                continue
            u = v.copy()
            for i,h in enumerate(v):
                if h:
                    for j,k in matrix[i]:
                        u[j] += k*h
            visit(s, [a % 5 for a in u])
    d = len(next(iter(actions.values())))
    visit("", [1]+[0]*(d-1))
    print("Bound", maximum, "total", sum(counts.values()), "distinct", len(seen))
    return counts, duplicates


if __name__ == "__main__":
    matrices = tables()
    binary = {c:action(matrices, c) for c in "xy"}
    counts, matches = enumerate_words(binary, 3, 22)
    p,q = "xyxyx","yxyxy"
    check(sum(counts.values()) == 35949 and counts[22] == 11320)
    check(matches == [(p+p+"xy"+q+q, q+q+"yx"+p+p)])
    print("Unique binary pair", matches[0])
    ternary = {c:action(matrices, "y"*i+"x"+"y"*(5-i))
               for c,i in zip("abc", (1,2,4))}
    counts, matches = enumerate_words(ternary, 2, 30)
    check(sum(counts.values()) == 147256 and not matches)
