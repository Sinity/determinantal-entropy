# SPDX-License-Identifier: Apache-2.0
"""Rational priority optimization and independent tests for nonuniform cycle thinning.
All indexing is zero-based. The single outside edge of each cycle is the last edge.
"""

from fractions import Fraction as Q
from itertools import permutations
from math import prod
from random import Random


def optimize(n, rows):
    """rows is a list of dicts mapping each eligible index to its reward in the row."""
    if n < 1 or any(not row or any(not 0 <= i < n for i in row) for row in rows):
        raise ValueError("nonempty sets on n candidates required")
    size = 1 << n
    gain = [[0] * size for _ in range(n)]
    for row in rows:
        mask = sum(1 << i for i in row)
        for i, reward in row.items():
            gain[i][mask] += Q(reward)
    for weights in gain:
        for i in range(n):
            bit = 1 << i
            for mask in range(size):
                if mask & bit:
                    weights[mask] += weights[mask ^ bit]
    bound = [Q(0)] * size
    first = [None] * size
    for mask in range(1, size):
        bound[mask], first[mask] = max(
            (gain[i][mask] + bound[mask ^ (1 << i)], i)
            for i in range(n)
            if mask & (1 << i)
        )
    order = []
    mask = size - 1
    while mask:
        i = first[mask]
        order.append(i)
        mask ^= 1 << i
    return tuple(order), bound


def verify(n, rows, order, bound):
    """Verify all upper inequalities directly without using the gain transform."""
    assert sorted(order) == list(range(n)) and len(bound) == 1 << n and bound[0] == 0
    for mask in range(1, 1 << n):
        for i in range(n):
            if mask & (1 << i):
                gain = sum(
                    row[i]
                    for row in rows
                    if i in row and all(mask & (1 << j) for j in row)
                )
                assert bound[mask] >= gain + bound[mask ^ (1 << i)]
    assert bound[-1] == sum(next(row[i] for i in order if i in row) for row in rows)


def shares(rho, price):
    """Build the complete family of contests from all patterns of failed coins."""
    rows = []
    n = len(rho)
    for mask in range(1, 1 << n):
        probability = prod((1 - p if mask & (1 << i) else p) for i, p in enumerate(rho))
        rows.append(
            {
                j: probability * price[j] * p / (1 - p)
                for j, p in enumerate(rho)
                if mask & (1 << j)
            }
        )
    return rows


def sequential(order, rho, price):
    value, reach = 0, 1
    for j in order:
        reach *= rho[j]
        value += price[j] * reach
    return value


def experiment(rho, price, missing):
    """Enumerate all trees and thinnings directly. No prediction formula is used."""
    p = tuple(rho) + (Q(2, 7),)
    n = len(rho)
    assert len(missing) == n + 1 and min(missing) > 0
    mass = [Q(0)] * (2 << n)
    total = sum(missing)
    for word in range(2 << n):
        for i, weight in enumerate(missing):
            if word & (1 << i):
                continue
            mass[word] += Q(weight, total) * prod(
                q if word & (1 << j) else 1 - q for j, q in enumerate(p) if j != i
            )
    assert sum(mass) == 1
    answer = 0
    for j, cost in enumerate(price):
        for seen in range(1 << n):
            if seen & (1 << j):
                continue
            predictions = []
            marginal = 0
            for outside in (0, 1):
                word = seen | (outside << n)
                one = mass[word | (1 << j)]
                both = one + mass[word]
                assert both > 0
                predictions.append(one / both)
                marginal += both
            answer += cost * marginal * abs(predictions[0] - predictions[1])
    return answer


def main():
    rng = Random(20261228)
    directed = [{0: 1, 1: 0}, {1: 1, 2: 0}, {2: 1, 0: 0}]
    order, cert = optimize(3, directed)
    verify(3, directed, order, cert)
    assert cert[-1] == 2
    for n in range(3, 8):
        rows = []
        for _ in range(20):
            indices = rng.sample(range(n), rng.randrange(1, n + 1))
            rows.append({i: rng.randrange(-8, 9) for i in indices})
        order, cert = optimize(n, rows)
        verify(n, rows, order, cert)
        assert cert[-1] == max(
            sum(next(row[i] for i in perm if i in row) for row in rows)
            for perm in permutations(range(n))
        )
    cases = 0
    for n in range(2, 7):
        for _ in range(4):
            rho = [Q(rng.randrange(1, 10), 10) for _ in range(n)]
            price = [Q(rng.randrange(0, 11), 7) for _ in range(n)]
            rows = shares(rho, price)
            order, cert = optimize(n, rows)
            verify(n, rows, order, cert)
            scheduled = sorted(
                range(n), key=lambda j: -price[j] * rho[j] / (1 - rho[j])
            )
            value = sequential(scheduled, rho, price)
            assert (
                value
                == cert[-1]
                == max(sequential(perm, rho, price) for perm in permutations(range(n)))
            )
            assert (
                experiment(rho, price, [rng.randrange(1, 15) for _ in range(n + 1)])
                <= value
            )
            t = Q(1, 10**7)
            missing = [t ** (1 + scheduled.index(i)) for i in range(n)] + [Q(1)]
            achieved = experiment(rho, price, missing)
            assert Q(0) <= value - achieved < Q(1, 10000)
            cases += 1
    print(
        "Verified 6 priority problems and",
        cases,
        "heterogeneous cycles at two weight choices each.",
    )


if __name__ == "__main__":
    main()
