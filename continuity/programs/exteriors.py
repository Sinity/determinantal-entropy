# SPDX-License-Identifier: Apache-2.0
# Copyright 2026 Sinity

"""Finite conditional oscillations of Toeplitz determinantal laws.

Run with Python 3.9+ (standard library). All arithmetic is exact. Starting
from inclusion probabilities only, enumerate every binary string on eleven
sites. Place the predicted bit at the middle or the right edge. For each
inner radius, compare every extension out to the edge of this finite window.
A finite width is a lower bound on the corresponding essential oscillation.
This is a numerical cross-check, not a proof about infinite conditioning.
"""

from fractions import Fraction


def require(ok):
    if not ok:
        raise ArithmeticError("failed exact check")


def determinant(a):
    """Fraction-free elimination. Positive definite minors need no pivots."""
    last = 1
    for k in range(len(a)):
        pivot = a[k][k]
        require(pivot > 0)
        for i in range(k + 1, len(a)):
            for j in range(k + 1, len(a)):
                num = pivot * a[i][j] - a[i][k] * a[k][j]
                a[i][j], rem = divmod(num, last)
                require(rem == 0)
        last = pivot
    return last


def masses(size, scale, coeff):
    """Return exact atom probabilities times scale**size, in bitmask order."""
    c = list(coeff) + [0] * (size - len(coeff))
    p = []
    for mask in range(1 << size):
        sites = [i for i in range(size) if mask >> i & 1]
        a = [[c[abs(i - j)] for j in sites] for i in sites]
        p.append(determinant(a) * scale ** (size - len(sites)))
    # Invert P(all of A occupied) = sum_{B containing A} P(exactly B).
    for i in range(size):
        bit = 1 << i
        for mask in range(1 << size):
            if not mask & bit:
                p[mask] -= p[mask | bit]
    require(min(p) > 0 and sum(p) == scale**size)
    return p


def check(p, radius, sides, critical):
    # Low bits first. Each step outwards adds one or two new high bits.
    origin = radius
    offsets = (-1,) if sides == 1 else (-1, 1)
    sites = [origin + d * sign for d in range(1, radius + 1) for sign in offsets]
    count = 1 << len(sites)
    q, weights = [], []
    for word in range(count):
        mask = sum(((word >> j) & 1) << site for j, site in enumerate(sites))
        total = p[mask] + p[mask | (1 << origin)]
        q.append(Fraction(p[mask | (1 << origin)], total))
        weights.append(total)
    require(sum(weights) == sum(p))
    for word, value in enumerate(q):
        for j in range(len(sites)):
            if not word >> j & 1:
                require(q[word | (1 << j)] <= value)
    for n in range(radius + 1):
        stride = 1 << (sides * n)
        worst = Fraction(-1)
        mean = Fraction()
        for w in range(stride):
            values = q[w::stride]
            lo, hi = min(values), max(values)
            # Ones and zeros on the whole exterior attain the two extrema.
            require(lo == values[-1] and hi == values[0])
            width = hi - lo
            if width > worst:
                worst, witness = width, w
            mean += sum(weights[w::stride]) * width
        mean /= sum(p)
        require(0 <= mean <= worst <= 1)
        if n:
            # At fixed outer radius both quantities decrease under refinement.
            require(worst <= prev_worst and mean <= prev_mean)
        prev_worst, prev_mean = worst, mean
        if critical:
            # On the all-ones cylinder the rescaled incoming correction z
            # iterates z -> 1/(2-z) from +/-u. Its n-th iterate has bottom
            # row (-n,n+1) and determinant 1. Undo the rescaling by four.
            u = Fraction(radius - n, radius - n + 1)
            exact = sides * u / (2 * ((n + 1)**2 - (n * u)**2))
            require(worst == exact == q[stride - 1] - q[-1])
            require(q[-1] == Fraction(1, 2) - Fraction(sides * radius, 4 * (radius + 1)))
        if n == 3:
            bits = format(witness, "0%db" % (sides * n))[::-1]
            print(f"  sides={sides} N={radius} n={n} max={worst} witness={bits}")
    require(worst == mean == 0)


def main():
    # Coefficients in order of absolute lag. Here x = cos(theta).
    size = 11
    cases = [
        ("(1+x)/2", 4, (2, 1)),
        ("(1+x)^2/4", 16, (6, 4, 1)),
        ("(2+3x-x^3)/4", 32, (16, 9, 0, -1)),
        ("(1+x)^3/16", 128, (20, 15, 6, 1)),
        ("(1+cos(2 theta))/2", 4, (2, 0, 1)),
        # (1+T_3((3x+1)/4))/2, with T_3(y)=4y^3-3y.
        ("(27x^3+27x^2-27x+5)/32", 256, (148, -27, 54, 27)),
        # Infinite range. 1/(5-4x) has coefficients 2^(-|j|)/3.
        ("(1-x)/(5-4x)", 12 << (size - 1),
         [2 << (size - 1)] + [-(1 << (size - 1 - j)) for j in range(1, size)]),
    ]
    for name, scale, coeff in cases:
        print(name)
        p = masses(size, scale, coeff)
        for sides in (1, 2):
            check(p, (size - 1) // sides, sides, name == "(1+x)/2")
    print("All exact checks passed.")


if __name__ == "__main__":
    main()
