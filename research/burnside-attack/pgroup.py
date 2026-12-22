"""R = R(2,5) and Gamma = R x| <s> (s = the shear a -> a b^-1, b -> b) for Python, on top of fastr.hpp.

Elements of R are bytes of length 34 (exponents of x1..x34).  The library is compiled on first use into
$BURNSIDE_ATTACK_BUILD (default: a folder in the system temp directory); nothing is built in the repository.
"""
import ctypes, json, os, subprocess, tempfile
from pathlib import Path

HERE = Path(__file__).parent
_build = Path(os.environ.get('BURNSIDE_ATTACK_BUILD', Path(tempfile.gettempdir()) / 'burnside-attack-build'))
_build.mkdir(parents=True, exist_ok=True)
_lib = _build / 'libfastr.so'
_srcs = [HERE / n for n in ('fastr_c.cpp', 'fastr.hpp', 'rgroup.hpp', 'hww_data.hpp')]
if not _lib.exists() or _lib.stat().st_mtime < max(p.stat().st_mtime for p in _srcs):
    subprocess.check_call(['c++', '-O2', '-std=c++17', '-shared', '-fPIC', str(_srcs[0]), '-o', str(_lib)])
_c = ctypes.CDLL(str(_lib))
_c.fr_init()
N = 34
ONE = bytes(N)
WT = [1, 1, 2, 3, 3, 4, 4, 4, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 10, 11, 11, 12]
LAYER = {c: [i for i in range(N) if WT[i] == c] for c in range(1, 13)}   # 0-based positions of weight c


def mul(a, b):
    o = ctypes.create_string_buffer(N)
    _c.fr_mul(a, b, o)
    return o.raw


def inv(a):
    o = ctypes.create_string_buffer(N)
    _c.fr_inv(a, o)
    return o.raw


def ev(w):
    o = ctypes.create_string_buffer(N)
    _c.fr_ev(w.encode(), o)
    return o.raw


def prod(xs):
    xs = list(xs)
    o = ctypes.create_string_buffer(N)
    _c.fr_prod(b''.join(xs), len(xs), o)
    return o.raw


def power(a, k):
    return prod([a] * (k % 5))


def gen(i, e=1):
    v = bytearray(N)
    v[i - 1] = e % 5
    return bytes(v)


def comm(x, y):
    """x^-1 y^-1 x y"""
    return prod([inv(x), inv(y), x, y])


def conj(x, u):
    """u x u^-1"""
    return prod([u, x, inv(u)])


def depth(a):
    """weight of the first nonzero generator; 13 for the identity"""
    for i in range(N):
        if a[i]:
            return WT[i]
    return 13


# definitions x_k = [x_j, x_i] = x_j^-1 x_i^-1 x_j x_i  (relations of hww.json with a one-letter tail, first occurrence)
_rel = json.loads((HERE / 'hww.json').read_text())
DEF = {}
for (j, i), t in _rel:
    if len(t) == 1 and t[0] not in DEF:
        DEF[t[0]] = (j, i)
assert sorted(DEF) == list(range(3, 35))
for k, (j, i) in DEF.items():
    assert comm(gen(j), gen(i)) == gen(k)


class Hom:
    """An endomorphism of R given by the images of a = x1 and b = x2."""

    def __init__(self, ia, ib):
        im = {1: ia, 2: ib}
        for k in range(3, 35):
            j, i = DEF[k]
            im[k] = comm(im[j], im[i])
        self.table = b''.join(im[k] for k in range(1, 35))

    def __call__(self, a):
        o = ctypes.create_string_buffer(N)
        _c.fr_apply(self.table, a, o)
        return o.raw


SIGMA = [Hom(ev('a' + 'B' * k), ev('b')) for k in range(5)]   # SIGMA[k] = sigma^k


def winv(w):
    return w[::-1].swapcase()


def red(w):
    s = []
    for c in w:
        if s and s[-1] == c.swapcase():
            s.pop()
        else:
            s.append(c)
    return ''.join(s)


def wsigma(w, k=1):
    k %= 5
    im = {'a': 'a' + 'B' * k, 'A': 'b' * k + 'A', 'b': 'b', 'B': 'B'}
    return red(''.join(im[c] for c in w))


# ---- Gamma = R x| <s>:  pairs (r, k) meaning r s^k, with s r s^-1 = sigma(r) ----
def gmul(x, y):
    return mul(x[0], SIGMA[x[1]](y[0])), (x[1] + y[1]) % 5


def ginv(x):
    k = (-x[1]) % 5
    return SIGMA[k](inv(x[0])), k


def gpow(x, n):
    r = (ONE, 0)
    for _ in range(n):
        r = gmul(r, x)
    return r


GONE = (ONE, 0)
S = (ONE, 1)


def gw(word):
    """word over a, b, A, B, s, S"""
    r = GONE
    for c in word:
        r = gmul(r, {'s': S, 'S': (ONE, 4)}.get(c) or (ev(c), 0))
    return r


if __name__ == '__main__':
    import random
    random.seed(1)
    for w in ['aabAAB', 'abbaBABaabA', 'bAbbaBa']:
        for k in range(5):
            assert SIGMA[k](ev(w)) == ev(wsigma(w, k)), (w, k)
    assert SIGMA[1](SIGMA[4](ev('abAAb'))) == ev('abAAb')
    J = {'aabAAB': 'aabAABaBBabAbbABababABABaBabAbABabbabABBAB', 'aabABAB': 'aabABABaBBabAbABababABBABaBabAABabbabAbbAB'}
    for w, j in J.items():
        g = (ev(w), 2)
        assert gpow(g, 5) == GONE and ev(j) == ONE
    # the helper of J1: C = (ABa) s commutes with g1 and has order five
    C = (ev('ABa'), 1); g1 = (ev('aabAAB'), 2)
    assert gmul(C, g1) == gmul(g1, C) and gpow(C, 5) == GONE
    assert gpow(gw('as'), 5) != GONE          # Gamma does not have exponent five
    print('pgroup ok')
