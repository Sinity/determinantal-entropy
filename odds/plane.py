# SPDX-License-Identifier: Apache-2.0
# Copyright 2026 Sinity
"""Exact finite checks for Lemma 3 and Proposition 5, with the kernel of
Proposition 7 restricted to a three-by-three square. Run with Python 3.9+.

We compare the finite matrix odds formula with inclusion-exclusion from
principal minors, then check every split into a partial inner word and a
shell. This does not approximate the infinite odds by a Fourier truncation.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import lcm
from pathlib import Path
from runpy import run_path

small = run_path(str(Path(__file__).resolve().parents[1] / "exteriors.py"))
det, require = small["determinant"], small["require"]
sites = sorted(product(range(-1, 2), repeat=2), key=lambda x: x != (0, 0))
n = len(sites)
full = (1 << n) - 2  # Site zero is the hole.


def coefficient(a, b):
    # Fourier coefficients of 64 f = (2 - 2 cos x - 2 cos y)^2.
    lag = tuple(sorted(abs(x - y) for x, y in zip(a, b)))
    return {(0, 0): 8, (0, 1): -4, (0, 2): 1, (1, 1): 2}.get(lag, 0)


def minor(matrix, mask):
    idx = [i for i in range(n) if mask >> i & 1]
    return det([[matrix[i][j] for j in idx] for i in idx])


def costs(matrix):
    # matrix = 64 K or 64 (I-K). Eliminate the identity alongside it.
    a = [[Fraction(x) for x in row] + [Fraction(i == j) for j in range(n)]
         for i, row in enumerate(matrix)]
    for i in range(n):
        diag = a[i][i]
        require(diag > 0)
        a[i] = [x / diag for x in a[i]]
        for k in range(n):
            if k != i:
                a[k] = [x - a[k][i] * y for x, y in zip(a[k], a[i])]
    odds = [[64 * row[n + j] - (i == j) for j in range(n)]
            for i, row in enumerate(a)]
    # The normalized minimum is the Schur complement at the hole.
    scale = lcm(*(x.denominator for row in odds for x in row))
    scaled = [[int(x * scale) for x in row] for row in odds]
    return {b: Fraction(minor(scaled, b | 1), scale * minor(scaled, b))
            for b in range(0, 1 << n, 2)}


def main():
    kernel = [[coefficient(a, b) for b in sites] for a in sites]
    plus = costs(kernel)
    minus = costs([[64 * (i == j) - x for j, x in enumerate(row)]
                   for i, row in enumerate(kernel)])
    atom = [minor(kernel, s) * 64 ** (n - bin(s).count("1")) for s in range(1 << n)]
    for i in range(n):
        for s in range(1 << n):
            if not (s >> i & 1):
                atom[s] -= atom[s | (1 << i)]
    require(min(atom) > 0 and sum(atom) == 64**n)

    @lru_cache(None)
    def mass(a, b):
        """Scaled probability of ones on a, zeros on b, hole either way."""
        free = full ^ (a | b)
        if not free:
            return atom[a], atom[a | 1]
        i = free & -free
        x, y = mass(a | i, b)
        u, v = mass(a, b | i)
        return x + u, y + v

    @lru_cache(None)
    def prediction(a, b):
        x, y = mass(a, b)
        return Fraction(y, x + y)

    @lru_cache(None)
    def width(a, b, shell):
        return prediction(a, b | shell) - prediction(a | shell, b)

    @lru_cache(None)
    def weighted(a, b, shell):
        hidden = full ^ (a | b | shell)
        if not hidden:
            return sum(mass(a, b)) * width(a, b, shell)
        i = hidden & -hidden
        return weighted(a | i, b, shell) + weighted(a, b | i, shell)

    strict = 0
    for word in product(range(4), repeat=n - 1):
        a, b, shell = (sum(2 << i for i, label in enumerate(word) if label == k)
                       for k in range(3))
        if a | b == full:
            t = prediction(a, b)
            require(t == 1 / (1 + plus[b]) == 1 - 1 / (1 + minus[a]))
        w = width(a, b, shell)
        lhs = sum(mass(a, b)) * w
        rhs = weighted(a, b, shell)
        require(0 <= lhs <= rhs)
        strict += lhs < rhs
    require(strict > 0)
    print(f"{2**(n-1)} endpoint pairs, {4**(n-1)} comparisons, {strict} strict")


if __name__ == "__main__":
    main()
