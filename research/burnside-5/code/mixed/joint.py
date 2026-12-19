"""codex-8e3d, #72. Independent checks for notes/JOINT.md.

The mixed certificate and relation are transcribed from Burnside-Membership,
pp. 2–3. The last check uses the marked Havas–Wall–Wamsley quotient.
"""
from pathlib import Path
import json
import re


def inv(word):
    return word[::-1].swapcase()


def reduce_word(word, order_five=True):
    # Collect entire syllables as signed powers, in a free group or free product.
    stack = []
    for z in word:
        key = z.lower()
        n = 1 if z == key else -1
        if stack and stack[-1][0] == key:
            n += stack.pop()[1]
        if order_five:
            n = (n+2) % 5 - 2
        if n:
            stack.append((key, n))
    return ''.join((z if n > 0 else z.upper()) * abs(n) for z, n in stack)


def by(word, h):
    return reduce_word(inv(h) + word + h)


def comm(a, b):
    return reduce_word(inv(a) + by(a, b))


def substitute(word, mapping):
    return ''.join(mapping[x] if x.islower() else inv(mapping[x.lower()]) for x in word)


def certificate():
    def norm(word, k):
        row = 'abcde'
        return ''.join(substitute(word, {z: row[(i+k*j) % 5] for i, z in enumerate(row)})
                       for j in range(5))

    proof = 'BanAiabAkaDAkaDCdAJcdAKaEDcdAKadAKaBAIDAhMBadafAbaCgDclACgafAba'
    norms = [('daE', 1), ('ACb', 1), ('Cae', 2), ('aCb', 2), ('ECB', 1),
             ('C', 2), ('adB', 1), ('CAb', 1), ('Ba', 1), ('Abc', 2)]
    mapping = dict(zip('abcdefghijklmn',
                       ['a', 'b', 'Cac', 'Cbc'] + [norm(w, k) for w, k in norms]))
    expanded = substitute(proof, mapping)
    assert len(expanded) == 318 and not reduce_word(expanded, False)
    row = reduce_word(''.join(z for z in proof if z.lower() in 'abcd'), False)
    relation = row[2:] + row[:2]
    assert relation == 'bDDCdAccddBADABadbaCDcACbaBa'
    return relation


def operands(relation):
    # Mixed letters a,b,c,d represent u,v,C,D.
    R = reduce_word
    parts, z = [], ''
    for block in re.findall('[aAbB]+|[cCdD]+', relation):
        if block[0].lower() in 'ab':
            parts.append((block, inv(z)))
        else:
            z = R(z + block)

    def fold(blocks):
        return R(''.join(by(letter, h) for letter, h in blocks))

    def twist(blocks, h):
        return [(letter, R(g + h)) for letter, g in blocks]

    assert z == 'DDCdccddCD' and len(parts) == 7
    assert R(fold(parts) + z) == R(relation)
    # P = Z^-1 allows the rotation P -> P_2^Z P_1.
    Q = twist(parts[1:], z)
    assert Q[-1][1] == parts[0][1] == ''
    Q[-1] = (Q[-1][0] + parts[0][0], '')
    assert fold(Q) == R(by(fold(parts[1:]), z) + fold(parts[:1]))

    def shift(word, i):
        return by(word, 'c'*(i % 5))

    def d(i):
        return shift('d', i)

    def h(i):
        return shift('dd', i)

    r = R('d' + inv(h(4)))
    f = R(r + inv(d(1)))
    G = R(h(4) + h(0) + d(1))
    F = by(G, inv(d(1)))
    assert by(z, r) == G and by(z, f) == F
    X = R(d(1) + inv(d(4)))
    assert R(G + X + shift(F, 3)) == R(''.join(h(i) for i in [4, 0, 1, 2, 3]))
    # By the norm of D^2, X = (Q^r)(Q^(f C^3)).
    blocks = twist(Q, r) + twist(Q, f + 'ccc')
    E = R(shift(X, 3) + shift(X, 1))
    V = shift(X, 4)
    assert E == 'cdCD' and V == R(d(0) + inv(d(3)))
    assert R(E + V) == inv(shift(E, -1))
    assert E == R(shift(V, -1) + shift(V, 2))
    first = twist(blocks, 'ccc') + twist(blocks, 'c')
    second = twist(blocks, 'cccc')
    assert (len(first), len(second), len({g for _, g in first+second})) == (24, 12, 27)
    return comm(E, V)


def shear(Y):
    # Independent row letters u,v,s. Here x^5 suffices for free-product checks.
    R = reduce_word
    p = 'Vu'
    b = R(inv(p) + 'Sv')
    q = comm(p, 'u')
    c, d = by(q, 'uu'), by(q, 'uuu')
    assert d == 'uvUV' and c == by(d, 'U')
    w = comm(d, inv(c))
    T = by(w, inv(b))
    C, D = by('u', 's'), by('v', 's')
    k = R(inv(D) + 'v')
    assert inv(b) == R('s' + inv(D) + p)
    ys = R(substitute(Y, dict(a='u', b='v', c=C, d=D)))
    assert ys == by(w, 's') and T == by(ys, inv(D) + p)

    def alpha(i, word):
        return R(substitute(word, dict(u='u', v='v', s=by('s', 'v'*(i % 5)))))

    # d^y = v s v^-1 s^-1 since d = u v u^-1 v^-1.
    dy = 'vsVS'
    assert alpha(-1, by(k, 'S')) == inv(dy)
    assert alpha(-1, by(comm(ys, k), 'S')) == comm(w, inv(dy))
    for i in range(5):
        m = R(inv(D)*i + 'v'*i)
        n = R(inv(D)*(i+1) + 'v'*(i+1))
        assert alpha(i, ys) == by(ys, m)
        assert alpha(i, T) == by(alpha(i+1, ys), 'V' + p)
        assert R(n + inv(m)) == by(k, D*i)
        assert alpha(i, comm(ys, k)) == by(comm(ys, by(k, D*i)), m)
    print("Ordinary certificate, 24 and 12 blocks, five shear equations verified.")


def weights():
    # Quotient by the tail from g20. Discard g2 in the y-exponent kernel.
    path = Path(__file__).resolve().parents[3] / 'burnside-collision/checks/HWW.json'
    wt = [0, 1, 0, 1, 2, 1, 3, 2, 1, 3, 2, 4, 3, 3, 2, 4, 4, 3, 3, 5]
    assert len(wt) == 20 and max(wt) == 5
    assert {i for i, n in enumerate(wt) if not n} == {0, 2}
    for (j, i), word in json.loads(path.read_text()):
        assert j > i > 0 and all(k > j for k in word)
        if i != 2 and j != 2:
            assert all(k > 19 or wt[k] >= wt[j] + wt[i] for k in word)
    print("Marked quotient through g19 has y-exponent kernel of class at most 5.")


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    shear(operands(certificate()))
    weights()
