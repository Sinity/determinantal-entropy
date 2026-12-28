# SPDX-License-Identifier: Apache-2.0
"""Exact tests of extremizers with prescribed matroid dependencies."""

from fractions import Fraction as Q
from itertools import combinations
from math import prod
from random import Random


def experiment(r, rho, prices, weights, cols):
    n = len(prices)
    m = n + r
    prize = [prices[i] * rho[i] / (1 - rho[i]) for i in range(n)]
    # Independent failed coins valued at the best independent subset.
    # With nonnegative prices, any such set extends to a basis via exterior columns.
    from itertools import permutations

    def det(sel):
        return sum(
            (-1) ** sum(p[i] > p[j] for i, j in combinations(range(r), 2))
            * prod(cols[k][p[t]] for t, k in enumerate(sel))
            for p in permutations(range(r))
        )

    independent = set()
    for sel in combinations(range(m), r):
        if det(sel):
            independent.add(
                (sum(1 << j for j in sel if j < n), sum(prize[j] for j in sel if j < n))
            )
    bound = sum(
        prod((1 - p if word >> i & 1 else p) for i, p in enumerate(rho))
        * max(score for mask, score in independent if mask & word == mask)
        for word in range(1 << n)
    )
    # Enumerate deleted bases of a scaled matrix projection.
    deletions = []
    for sel in combinations(range(m), r):
        minor = det(sel) ** 2
        if not minor:
            continue
        value = minor * prod(weights[j] for j in sel)
        deletions.append((sum(1 << i for i in sel), value))
    normalizer = sum(q for _, q in deletions)
    mass = [Q(0)] * (1 << m)
    retention = rho + [Q(2, 5)] * r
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
    return bound - total


if __name__ == "__main__":
    rng = Random(20261228)
    tests, worst = 0, Q(0)
    for targets in [
        [(1, 0), (1, 0), (0, 1)],
        [(1, 0), (0, 0), (0, 1), (1, 1), (1, -1)],
        [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (1, 1, 1)],
        [(1, 0, 0), (1, 0, 0), (0, 1, 0), (1, -1, 0), (0, 0, 1), (0, 0, 0)],
    ]:
        r = len(targets[0])
        n = len(targets)
        cols = targets + [tuple(int(i == j) for i in range(r)) for j in range(r)]
        for trial in range(3):
            rho = [Q(rng.randrange(1, 10), 10) for i in range(n)]
            prices = [Q(rng.randrange(0, 14), 5) for i in range(n)]
            order = sorted(range(n), key=lambda i: -prices[i] * rho[i] / (1 - rho[i]))
            t = Q(1, 10**15)
            weights = [t ** (1 + order.index(i)) for i in range(n)] + [Q(1)] * r
            worst = max(worst, experiment(r, rho, prices, weights, cols))
            experiment(
                r, rho, prices, [rng.randrange(1, 20) for _ in range(n + r)], cols
            )
            tests += 2
    assert worst < Q(1, 10**6)
    print("Matroid tests:", tests, ". Largest small-t gap:", float(worst))
