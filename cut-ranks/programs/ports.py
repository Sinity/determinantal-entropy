# SPDX-License-Identifier: Apache-2.0
"""Exact test of the two bounds for projections at cut rank one, Theorem 4.

A random integer matrix with columns F and e and positive column weights gives a random basis with
probability proportional to weight times squared minor. The sites of F are thinned, e is not.
The program compares both conditional sums with the longest circuit and cocircuit through e and
checks that the two scalings of Section 5 come close to them.
"""

from fractions import Fraction as Q
from itertools import combinations
from math import prod
from random import Random


def det(a):
    if not a:
        return 1
    return sum((-1) ** i * v * det([r[:i] + r[i + 1:] for r in a[1:]]) for i, v in enumerate(a[0]) if v)


def minors(rows):
    k, size = len(rows), len(rows[0])
    return {
        sum(1 << i for i in s): d * d
        for s in combinations(range(size), k)
        if (d := det([[r[i] for i in s] for r in rows]))
    }


def port(bases, size):
    """Largest circuit through the last element, minus that element."""
    e, best = 1 << size - 1, 0
    for b in bases:
        if not b & e:
            # i in the circuit of b + e if b - i + e is a basis
            best = max(best, sum(1 for i in range(size - 1) if b >> i & 1 and (b ^ 1 << i | e) in bases))
    return best


def sums(square, weight, rho):
    """T_U, T_D and the weight s of the law without e."""
    size = len(weight)
    n, e = size - 1, 1 << size - 1
    full = (1 << n) - 1
    laws, mass = [], []
    for present in (0, e):
        latent = {
            b & full: v * prod(weight[i] for i in range(size) if b >> i & 1)
            for b, v in square.items() if b & e == present
        }
        z = sum(latent.values())
        mass.append(z)
        word = [Q(0)] * (1 << n)
        for b, v in latent.items():
            s = b
            while True:  # subsets s of b are the retained sets
                k, all_ = bin(s).count("1"), bin(b).count("1")
                word[s] += v / z * rho**k * (1 - rho) ** (all_ - k)
                if not s:
                    break
                s = s - 1 & b
        laws.append(word)
    out = []
    for law in laws:
        total = Q(0)
        for j in range(n):
            for w in range(1 << n):
                if w >> j & 1:
                    continue
                m = [(u[w | 1 << j], u[w | 1 << j] + u[w]) for u in laws]
                if m[0][1] and m[1][1]:
                    gap = m[0][0] / m[0][1] - m[1][0] / m[1][1]
                    assert gap >= 0
                    total += (law[w] + law[w | 1 << j]) * gap
        out.append(total)
    return out[0], out[1], mass[0] / sum(mass)


def main():
    rng, count, worst = Random(5), 0, Q(0)
    while count < 60:
        n = rng.randint(2, 5)
        k = rng.randint(1, n)
        rows = [[rng.choice((-1, 0, 0, 1, 2)) for _ in range(n + 1)] for _ in range(k)]
        square = minors(rows)
        size, e = n + 1, 1 << n
        if not any(b & e for b in square) or all(b & e for b in square):
            continue  # e is a loop, a coloop, or the rank is not full
        rho = rng.choice((Q(1, 5), Q(1, 2), Q(4, 5)))
        c = port(set(square), size)
        d = port({(1 << size) - 1 ^ b for b in square}, size)
        h, g = sum(rho**i for i in range(1, c + 1)), rho * d / ((1 - rho) * d + rho)
        for _ in range(3):
            up, low, _s = sums(square, [Q(10) ** rng.randint(-2, 2) for _ in range(size)], rho)
            assert up <= h and low <= g
        t = Q(1, 10**5)
        # a basis b without e whose circuit is as large as possible
        b = next(b for b in square if not b & e
                 and sum(1 for i in range(n) if b >> i & 1 and (b ^ 1 << i | e) in square) == c)
        weight, step = [t ** (3 * n)] * size, 0
        for i in range(size):
            if b >> i & 1:
                other = b ^ 1 << i | e
                step += other in square
                weight[i] = square[other] / t**step if other in square else Q(1)
        weight[n] = Q(square[b])
        up = sums(square, weight, rho)[0]
        # a basis with e that has as many replacements of e as possible
        b = next(b for b in square if b & e
                 and sum(1 for i in range(n) if not b >> i & 1 and (b ^ e | 1 << i) in square) == d)
        weight = [1 / t if b >> i & 1 else Q(1, square.get(b ^ e | 1 << i, 1)) for i in range(size)]
        low = sums(square, weight, rho)[1]
        worst = max(worst, h - up, g - low)
        assert 0 <= h - up < Q(1, 100) and 0 <= g - low < Q(1, 100)
        count += 1
    print(f"Verified both bounds for {count} representations. Largest gap of the scalings: {float(worst):.2e}")


if __name__ == "__main__":
    main()
