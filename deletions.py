# SPDX-License-Identifier: Apache-2.0
"""Exact tests of the heterogeneous cut-rank inequality and its sharpness."""

from fractions import Fraction as Q
from itertools import combinations
from math import comb, prod
from random import Random


def experiment(r, rho, prices, weights, exterior, *, product_sample=False):
    n = len(prices)
    m = n + r
    prize = [prices[i] * rho[i] / (1 - rho[i]) for i in range(n)]
    # Independent failed coins, valued at the r highest scores.
    bound = sum(
        prod((1 - p if word >> i & 1 else p) for i, p in enumerate(rho))
        * sum(sorted((prize[i] for i in range(n) if word >> i & 1), reverse=True)[:r])
        for word in range(1 << n)
    )
    # Enumerate deleted bases of a scaled Vandermonde projection.
    deletions = []
    for sel in combinations(range(m), r):
        minor = (
            1 if product_sample else prod((i - j) ** 2 for i, j in combinations(sel, 2))
        )
        value = minor * prod(weights[j] for j in sel)
        deletions.append((sum(1 << i for i in sel), value))
    normalizer = sum(q for _, q in deletions)
    mass = [Q(0)] * (1 << m)
    retention = rho + [exterior] * r
    for deleted, weight in deletions:
        mask = ((1 << m) - 1) ^ deleted
        word = mask
        while True:
            prob = prod(
                (p if word >> i & 1 else 1 - p)
                for i, p in enumerate(retention)
                if mask >> i & 1
            )
            mass[word] += Q(weight, normalizer) * prob
            if word == 0:
                break
            word = (word - 1) & mask
    assert sum(mass) == 1
    total = Q(0)
    for j in range(n):
        for seen in range(1 << n):
            if seen & (1 << j):
                continue
            weight = 0
            values = []
            for outside in range(1 << r):
                word = seen | (outside << n)
                one = mass[word | (1 << j)]
                den = mass[word] + one
                if den:
                    values.append(one / den)
                    weight += den
            if weight:
                total += prices[j] * weight * (max(values) - min(values))
    assert 0 <= total <= bound, (n, r, total, bound)
    return bound, bound - total


def main():
    rng = Random(20261228)
    homogeneous = unequal = samples = 0
    worst = Q(0)
    for n in range(1, 6):
        for r in range(n + 1):
            for p in (Q(1, 3), Q(3, 4)):
                expected = (
                    p
                    / (1 - p)
                    * sum(
                        min(i, r) * comb(n, i) * (1 - p) ** i * p ** (n - i)
                        for i in range(n + 1)
                    )
                )
                for t in (Q(1), Q(1, 10**18)):
                    weights = [t ** (i + 1) for i in range(n)] + [Q(1)] * r
                    bound, gap = experiment(r, [p] * n, [1] * n, weights, p)
                    assert bound == expected
                    if t < 1:
                        worst = max(worst, gap)
                    homogeneous += 1

            rho = [Q(rng.randrange(1, 10), 10) for _ in range(n)]
            prices = [Q(rng.randrange(0, 14), 5) for _ in range(n)]
            order = sorted(range(n), key=lambda i: -prices[i] * rho[i] / (1 - rho[i]))
            t = Q(1, 10**20)
            scaled = [t ** (1 + order.index(i)) for i in range(n)] + [Q(1)] * r
            arbitrary = [rng.randrange(1, 20) for _ in range(n + r)]
            for exterior in (Q(2, 5), Q(1)):
                _, gap = experiment(r, rho, prices, scaled, exterior)
                worst = max(worst, gap)
                experiment(r, rho, prices, arbitrary, exterior)
                unequal += 2
        # Delete m sites by product weights alone. Include m greater than n.
        for m in range(n + 2):
            weights = scaled[:n] + [Q(1)] * m
            _, gap = experiment(m, rho, prices, weights, Q(1), product_sample=True)
            worst = max(worst, gap)
            samples += 1
    assert worst < Q(1, 10**6)
    print(f"Checked {homogeneous} common and {unequal} unequal retention examples.")
    print(f"Checked {samples} product-weighted samples.")
    print(f"Largest small-t gap: {float(worst):.8g}")


if __name__ == "__main__":
    main()
