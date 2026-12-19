#!/usr/bin/env python3
"""Independent check of two scalar bounds in Burnside-Vanishing.tex, §2.

Written by codex-8e3d, 19 December 2026.
Run with Python 3 and the standard library only. No inputs or network needed.

The source is Burnside-Vanishing.tex, lines 388–434. Lines 388–410 give
A, B and C. Lines 417–434 specify an interval algorithm. This Python
implementation uses the manuscript as its specification. It checks just
the compact range [1/10000, 20]. The two analytic tails are on lines
411–415. Nothing here checks cocycles, the spectral argument or property (T).

The quantities printed are upper bounds for the maxima on the compact
range. No floating point arithmetic is used, even for formatting.
"""

from bisect import bisect_right
from fractions import Fraction

SCALE = 10**40
EXP_POWER = 36
M = 1 << EXP_POWER


def ceil_div(x, y):
    """Ceiling of the rational x/y for positive y."""
    return -((-x) // y)


def exp_bounds(x, y=1):
    """Return integers L,U with L/SCALE <= exp(-x/(y*SCALE)) <= U/SCALE."""
    # For z=x/(y*SCALE), use (1-z/M)^M <= exp(-z) <= (1+z/M)^(-M).
    # All arguments used here have 0 <= z < M. Both bases stay nonnegative.
    if not (y > 0 and 0 <= x < y * SCALE * M):
        raise ValueError("Invalid exponential argument")
    lower = SCALE - ceil_div(x, y * M)
    upper = ceil_div(SCALE**2 * y * M, SCALE * y * M + x)
    for _ in range(EXP_POWER):
        lower = lower**2 // SCALE
        upper = ceil_div(upper**2, SCALE)
    return lower, upper


def integral_tables(grid, exponentials):
    """Enclose integrals of exp(-u)/u using decreasing rectangle sums."""
    # Each endpoint is grid[i]/SCALE. lower[i] sums the right rectangles
    # to the last endpoint. upper[i] sums left rectangles plus the tail.
    # This permits lower[i]-lower[j] to bound an integral over [i,j]
    # from below, with no tail subtraction or loss of direction.
    lower = [0] * len(grid)
    upper = [0] * len(grid)
    upper[-1] = ceil_div(SCALE * exponentials[-1][1], grid[-1])
    for i in range(len(grid) - 2, -1, -1):
        a, b = grid[i], grid[i+1]
        lower[i] = lower[i+1] + (b-a) * exponentials[i+1][0] // b
        upper[i] = upper[i+1] + ceil_div((b-a) * exponentials[i][1], a)
    return lower, upper


def decimal_ceiling(n, digits):
    return f"{n // 10**digits}.{n % 10**digits:0{digits}d}"


def primitive_constants():
    """Rational comparisons used in the paper alternative in notes/walk.md."""
    c = Fraction(15, 56)
    s, t = Fraction(3, 7), Fraction(1, 3)
    # log((1+x)/(1-x)) = 2 sum x^(2k+1)/(2k+1), 0 < x < 1.
    log_5_2_lower = 2 * (s + s**3 / 3)
    log_4_upper = 4 * (t + t**3 / 3 + t**5 / (5 * (1 - t**2)))
    if not (log_5_2_lower > Fraction(9, 10) and log_4_upper < Fraction(139, 100)):
        raise ArithmeticError("Logarithm bounds failed")
    lower = c * (Fraction(3, 2) + Fraction(9, 10)) - Fraction(139, 100) + Fraction(3, 4)
    if lower != Fraction(1, 350) or 1 - 2 * c != Fraction(13, 28):
        raise ArithmeticError("Primitive constants failed")
    print(f"Rational comparison for the primitive at 3/2 gives a lower bound of {lower}.")


def main():
    primitive_constants()
    grid = [SCALE // 10**5]
    while grid[-1] < 60 * SCALE:
        grid.append(grid[-1] * 1001 // 1000)
    exponentials = [exp_bounds(x) for x in grid]
    lower, upper = integral_tables(grid, exponentials)

    def e1_upper(x, y):
        # E1(z) = integral from z to infinity of exp(-u)/u.
        # Move the first endpoint down to a grid point for an upper bound.
        index = bisect_right(grid, x // y) - 1
        if index < 0:
            raise ValueError("Grid starts too late")
        return upper[index]

    maxima = [0, 0]
    intervals = 0
    for i, (l, h) in enumerate(zip(grid, grid[1:])):
        if h < SCALE // 10000 or l > 20 * SCALE:
            continue
        intervals += 1
        # The numerator factors exp(-r/2), A and C decrease in r.
        # For C use its positive integral to see monotonicity, then use
        # C(l) = (1+l/2) E1(l/2) - exp(-l/2) to evaluate the upper bound.
        emin, emax = exp_bounds(l, 2)
        a = e1_upper(624*l, 1000) + e1_upper(2499*l, 1000)
        c = ceil_div((2*SCALE+l) * e1_upper(l, 2), 2*SCALE) - emin

        # B(r) includes the integral over [r, 10000*r]. Restrict to
        # [h, 10000*l], rounding the right endpoint down and capping
        # at the last grid point. Add the lower bound for exp(-h)/h.
        end = bisect_right(grid, 10000*l) - 1
        if end <= i+1:
            raise ValueError("Empty denominator subinterval")
        b = lower[i+1] - lower[end] + exponentials[i+1][0] * SCALE // h
        if b <= 0 or min(a, c) < 0:
            raise ArithmeticError("Unexpected sign")
        for j, (numerator, limit) in enumerate(((a, 47694), (c, 24285))):
            # Each factor is scaled by SCALE. Compare strict bounds before
            # rounding, with limits expressed in units of 1/100000.
            top, bottom = emax * numerator, b * SCALE
            if top * 100000 >= limit * bottom:
                raise ArithmeticError(f"Bound {j+1} failed at grid index {i}")
            maxima[j] = max(maxima[j], ceil_div(top * 10**10, bottom))

    if intervals != 12213:
        raise ArithmeticError(f"Unexpected interval count {intervals}")
    print(f"Checked {intervals} intervals covering [1/10000, 20].")
    for name, bound, limit in zip(("A", "C"), maxima, ("0.47694", "0.24285")):
        print(f"exp(-r/2) {name}(r)/B(r) <= {decimal_ceiling(bound, 10)} < {limit}")


if __name__ == "__main__":
    main()
