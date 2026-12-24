"""codex-8e3d, #873. Exact sufficient radii in FIXEDMODULE.md."""
from math import comb, isqrt


def ceilroot(x):
    return isqrt(x-1) + 1


def bounds(d):
    assert d >= 1
    h = 2*447 + 1
    if d == 1:
        return h, h, 1, 1
    n = d*d
    c = comb(n+2, 3) + comb(n+1, 2)
    length = ceilroot(5*c)
    assert length >= 4*d
    assert (2*length-1)//5 + 2*(d-1) < length
    assert 5*c <= length**2
    t = length-1
    u = 2*(d-1) + ceilroot(5*n)
    # Section 4. In D the two-block tests are syllable length two.
    ambient = 2*d if d <= 3 else t
    ambient5 = min(ambient, u)
    small = 2*d + 2
    return h*(small if d <= 3 else t), h*(small if d <= 3 else u), ambient, ambient5


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for dim in [1, 2, 3, 4, 8, 16]:
        print(dim, *bounds(dim))
