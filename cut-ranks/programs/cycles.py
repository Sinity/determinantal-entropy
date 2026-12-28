# SPDX-License-Identifier: Apache-2.0
"""Exact check of conditional widths on weighted cycles with one exterior edge.
The extremal cycle has missing-edge weights proportional to 1,t,...,t^n.
No external packages. All probability and bound comparisons use rational arithmetic.
"""

from fractions import Fraction as Q
from itertools import product


def distribution(n, rho, t):
    """Enumerate the deleted edge of the tree and every subset of retained tree edges."""
    m = n + 1
    probs = [Q(0)] * (1 << m)
    normalizer = sum(t**i for i in range(m))
    for omitted in range(m):
        others = [1 << i for i in range(m) if i != omitted]
        for bits in product((0, 1), repeat=n):
            count = sum(bits)
            word = sum(mask for mask, bit in zip(others, bits) if bit)
            probs[word] += (
                t**omitted * rho**count * (1 - rho) ** (n - count) / normalizer
            )
    assert sum(probs) == 1
    return probs


def check(n, rho, t):
    probs = distribution(n, rho, t)
    means = []
    for j in range(1, n + 1):
        bit = 1 << j
        mean = Q(0)
        for word in range(0, len(probs), 2):
            if word & bit:
                continue
            preds = []
            mass = Q(0)
            for outside in (0, 1):
                fixed = word | outside
                one = probs[fixed | bit]
                den = one + probs[fixed]
                assert den > 0
                mass += den
                s = sum(
                    (t**i for i in range(n + 1) if i != j and not fixed & (1 << i)),
                    Q(0),
                )
                assert one / den == rho * s / (s + (1 - rho) * t**j)
                preds.append(one / den)
            assert preds[0] >= preds[1]
            mean += mass * (preds[0] - preds[1])
        means.append(mean)
    assert sum(means) <= rho / (1 - rho)
    return means


def main():
    cases = 0
    for rho in (Q(1, 5), Q(1, 2), Q(4, 5)):
        for n in range(2, 8):
            for t in (Q(1), Q(1, 3), Q(1, 100000)):
                values = check(n, rho, t)
                cases += 1
                if t == Q(1, 100000):
                    for j, value in enumerate(values, 1):
                        assert abs(value - rho**j) < Q(1, 5000)
            if n == 7:
                print(
                    f"rho={rho}, n={n}, t={t}, sum={float(sum(values)):.7f}, "
                    f"fixed-n limit={float(sum(rho**j for j in range(1,n+1))):.7f}"
                )
    print(f"Passed {cases} exact finite cases. No infinite limit is tested.")


if __name__ == "__main__":
    main()
