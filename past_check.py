#!/usr/bin/env python3
# Copyright 2026 Sinity. SPDX-License-Identifier: Apache-2.0
"""Exact finite checks for The remote past of a stationary determinantal process.

Bit i represents site i, in time order. The first three sites are exterior.
An integer kernel row (k0, k1, ...) means f = (k0 + 2 sum kj cos(j t))/16.
"""
from fractions import Fraction as F

DEN = 16
EXT = 3
BLOCK = 5
N = EXT + BLOCK


def require(test):
    if not test:
        raise ArithmeticError("finite probability comparison failed")


def det(matrix):
    """Fraction-free elimination. Positive definite minors have positive pivots."""
    prev = 1
    for i, row in enumerate(matrix):
        pivot = row[i]
        require(pivot > 0)
        for lower in matrix[i + 1:]:
            for j in range(i + 1, len(row)):
                lower[j], rem = divmod(pivot * lower[j] - lower[i] * row[j], prev)
                require(rem == 0)
        prev = pivot
    return prev


def atoms(kernel):
    # All masses have common denominator DEN**N. The bounds on coefficients
    # ensure 0 <= f <= 1, allowing isolated contacts with either endpoint.
    require(2 * sum(map(abs, kernel[1:])) <= min(kernel[0], DEN - kernel[0]))
    k = kernel + (0,) * (N - len(kernel))
    weights = []
    for mask in range(1 << N):
        sites = [i for i in range(N) if mask >> i & 1]
        a = [[k[abs(i - j)] for j in sites] for i in sites]
        weights.append(det(a) * DEN ** (N - len(sites)))
    for i in range(N):
        for mask in range(1 << N):
            if not (mask >> i & 1):
                weights[mask] -= weights[mask | (1 << i)]
    require(min(weights) > 0 and sum(weights) == DEN**N)
    return weights


def prefixes(weights, exterior, bit):
    law = [[0] * (1 << j) for j in range(BLOCK + 1)]
    for mask, mass in enumerate(weights):
        if (mask & exterior) == bit * exterior:
            law[-1][mask >> EXT] += mass
    for j in reversed(range(BLOCK)):
        for w in range(1 << j):
            law[j][w] = law[j + 1][w] + law[j + 1][w + (1 << j)]
    return law


def predict(law, j, w):
    return F(law[j + 1][w + (1 << j)], law[j][w])


def check(p, q, bit):
    # Ratio P/Q, including the normalization of the conditioned law.
    ratios = [F(a * q[0][0], b * p[0][0]) for a, b in zip(p[-1], q[-1])]
    maximum = ratios[bit * ((1 << BLOCK) - 1)]
    require(max(ratios) == maximum >= 1)
    cost = F(0)
    sign = 2 * bit - 1
    for j in range(BLOCK):
        for w, mass in enumerate(p[j]):
            diff = predict(p, j, w) - predict(q, j, w)
            require(sign * diff >= 0)
            cost += 2 * F(mass, p[0][0]) * diff**2
    # log(maximum) = 2 atanh(t), so every partial sum is a lower bound.
    t = (maximum - 1) / (maximum + 1)
    require(cost <= 2 * sum(t**i / i for i in range(1, 32, 2)))

    # Given an initial prefix, average the forced last prediction using
    # ordinary weights on all the intervening bits. Compare with the
    # forced prediction that leaves those bits unobserved.
    j = BLOCK - 1
    for length in range(j + 1):
        for w, mass in enumerate(p[length]):
            completions = range(w, 1 << j, 1 << length)
            mixed = sum(F(p[j][v], mass) * predict(q, j, v) for v in completions)
            forced = F(sum(q[j + 1][v + (1 << j)] for v in completions),
                       q[length][w])
            ordinary = F(sum(p[j + 1][v + (1 << j)] for v in completions), mass)
            require(sign * mixed <= sign * forced <= sign * ordinary)


def main():
    for kernel in [(5,), (8, 4), (8, 0, 4), (7, 2, -1)]:
        weights = atoms(kernel)
        p = prefixes(weights, 0, 0)
        for exterior in range(1, 1 << EXT):
            for bit in (0, 1):
                check(p, prefixes(weights, exterior, bit), bit)
        print(kernel, "passed 14 forced laws, 32 words each")


if __name__ == "__main__":
    main()
