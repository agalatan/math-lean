# research/burnside-factors/TripleRows.py
"""codex-2127, #444. Right-coset upper bounds adapted from
codex-8e3d's Coset125.py. Run with assertions enabled.
"""
if not __debug__:
    raise SystemExit("Enable assertions for the coset check")


def inv(w):
    return w[::-1].swapcase()


def power(w, k):
    return w*k if k>=0 else inv(w)*(-k)


def reduce_word(word):
    stack = []
    for c in word:
        if stack and c == inv(stack[-1]):
            stack.pop()
        else:
            stack.append(c)
    return "".join(stack)


def check(r, q=None):
    # f_0=u, f_1=v, f_2=c, f_3=d, f_4=e. Three steps are definitions.
    u, v = "u", "v"
    c = power(v,r) + inv(u)
    d = power(c,r) + inv(v)
    e = inv(v) + power(u,r)
    seq = [u,v,c,d,e]
    relations = [power(seq[i],r) + inv(seq[i-1]) + inv(seq[(i+1)%5])
                 for i in range(5)]
    for i in (0,1,2):
        assert not reduce_word(relations[i])
    roots = ["u","v","uv","uV","uuV"]
    relators = [relations[4],relations[3]] + [w*5 for w in roots]
    if r == 0:
        # Standalone test u^2 v = v^2 u, independent of the recurrence.
        relators = ["uuvUVV"] + [w*5 for w in roots]
    if q is not None:
        # A second recurrence, on f_i^q with step two.
        relators.extend(power(seq[i],2*q)+power(seq[i-2],-q)
                        + power(seq[(i+2)%5],-q) for i in range(5))
    generators = ["u"]
    ALPHABET = "uUvV"  # xor 1 inverts a letter
    parent = [0, 1]  # 0 means missing, 1 names H
    edges = [[0] * 4, [0] * 4]


    def root(i):
        while parent[i] != i:
            i = parent[i]
        return i


    def loop(base, word):
        i = root(base)
        for letter in word:
            c = ALPHABET.index(letter)
            j = root(edges[i][c])
            if not j:
                # A fresh name for the actual endpoint, possibly named before.
                j = len(parent)
                assert j < 60000
                parent.append(j)
                edges.append([0] * 4)
                edges[i][c] = j
                edges[j][c ^ 1] = i
            i = j

        # The word fixes the starting coset. Equivalent names have equal
        # successors under each letter, so merge those recursively as well.
        pending = [(base, i)]
        while pending:
            i, j = sorted(map(root, pending.pop()))
            if i == j:
                continue
            parent[j] = i
            for c, target in enumerate(edges[j]):
                if target:
                    if edges[i][c]:
                        pending.append((edges[i][c], target))
                    else:
                        edges[i][c] = target


    def follow(i, word):
        for letter in word:
            i = root(edges[i][ALPHABET.index(letter)])
            assert i
        return i


    for word in generators:
        loop(1, word)
    i = 1
    while i < len(parent):
        if root(i) == i:
            for word in relators:
                loop(i, word)
        i += 1

    # Every word now has a path from 1, so these rows cover all actual cosets.
    live = {i for i in range(1, len(parent)) if root(i) == i}
    for i in live:
        for letter in ALPHABET:
            assert follow(i, letter + letter.swapcase()) == i
        for word in relators:
            assert follow(i, word) == i
    for word in generators:
        assert follow(1, word) == 1
    print(r, q, len(parent)-1, len(live))
    expected = 3125 if r == 2 else 1
    if q is not None:
        expected = 625 if q == 2 else 5
    assert len(live) == expected


for r in [-1,1,-2,2,0]:
    check(r)

for q in [1,2,-1,-2]:
    check(2,q)


def triple_checks():
    # Order is left, middle, right. Test every distinct index triple
    # in the exponent-five Heisenberg quotient in log coordinates.
    from itertools import permutations, product
    for i,j,k in permutations(range(5), 3):
        for a,b,c in product(range(5), repeat=3):
            if (a+b+c)%5 or (i*a+j*b+k*c)%5:
                continue
            if (a*b*(i-j)+a*c*(i-k)+b*c*(j-k))%5 == 0:
                assert a == b == c == 0
    # If abc=1, c=BA. The conjugated equation reads
    # a d^n b e^n c f^n=1. Use that f commutes with c
    # by moving f across c BEFORE substituting c=BA.
    for n in range(1,6):
        w = 'a'+'d'*n+'b'+'e'*n+'f'*n+'BA'
        assert reduce_word('BA'+w+'ab') == 'B'+'d'*n+'b'+'e'*n+'f'*n
    # Reflected systems and the two commutation signs.
    for a,b,c in product(range(1,5), repeat=3):
        if (a+b+c)%5 == (c-a)%5 == 0:
            assert a==c and (b+2*a)%5 == 0
    for i,j,t in product(range(5), repeat=3):
        if (t+i-j)%5 == (t+j-i)%5 == 0:
            assert i==j and t==0
    assert [25*(1+j) for j in (0,1,4)] == [25,50,125]
    assert [5*(1+j) for j in (0,1,4)] == [5,10,25]


triple_checks()
