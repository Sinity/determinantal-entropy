# SPDX-License-Identifier: Apache-2.0
"""Exact four-site checks of the example with three targets, for projections and for all kernels."""

from fractions import Fraction as Q
from itertools import combinations


def det(a):
    if not a:
        return 1
    return sum(
        (-1) ** i * v * det([row[:i] + row[i + 1 :] for row in a[1:]])
        for i, v in enumerate(a[0])
        if v
    )


def sub(a, rows, cols):
    return [[a[i][j] for j in cols] for i in rows]


def outer(v):
    norm = sum(x * x for x in v)
    return [[Q(x * y, norm) for y in v] for x in v]


def projection(t):
    # The two generating vectors are orthogonal. Their squared norms tend to 1 and 2.
    a = outer([1, t, t, 0])
    b = outer([0, 1, -1, t])
    return [[a[i][j] + b[i][j] for j in range(4)] for i in range(4)]


def restored(t):
    # B is the column of ones. Distinct off-diagonal entries in each column
    # of A restore the pair cuts modulo the exterior span.
    z = [t, t**2, t**3, 1]
    a = [[8, 1, 2, 0], [1, 8, 3, 0], [2, 3, 8, 0], [0, 0, 0, 0]]
    p = outer(z)
    delta = t**30
    return [
        [
            (1 - delta) * (int(i == j) - p[i][j])
            + delta * (Q(i == j, 2) + z[i] * a[i][j] * z[j] / Q(32))
            for j in range(4)
        ]
        for i in range(4)
    ]


def check(kernel, rho):
    # A singleton or triple cut has rank one iff it is nonzero.
    for size in (1, 2, 3):
        for sites in combinations(range(3), size):
            block = sub(kernel, sites, [j for j in range(4) if j not in sites])
            if size == 2:
                assert det(block) != 0
            else:
                assert any(x for row in block for x in row)

    # Convert inclusion probabilities to exact atom masses by inversion.
    mass = []
    for mask in range(16):
        sites = [i for i in range(4) if mask >> i & 1]
        mass.append(det(sub(kernel, sites, sites)) * rho ** sum(i < 3 for i in sites))
    for i in range(4):
        for mask in range(16):
            if not mask >> i & 1:
                mass[mask] -= mass[mask | 1 << i]
    assert min(mass) >= 0 and sum(mass) == 1

    total = 0
    for j in range(3):
        for inner in range(8):
            if inner >> j & 1:
                continue
            preds = []
            probability = 0
            for mask in (inner, inner + 8):
                one = mass[mask | 1 << j]
                both = one + mass[mask]
                if both:
                    probability += both
                    preds.append(one / both)
            if probability:
                total += probability * (max(preds) - min(preds))
    return total


if __name__ == "__main__":
    for p in (Q(1, 5), Q(1, 2), Q(4, 5)):
        for t in (Q(1, 3), Q(1, 10**5)):
            tight = p + p**2
            pure = check(projection(t), p)
            mixed = check(restored(t), p)
            assert 0 <= pure <= tight and 0 <= mixed <= tight + p**3
            if t < Q(1, 10):
                assert tight - pure < Q(1, 10**6)
                assert tight + p**3 - mixed < Q(1, 10**6)
                print(
                    f"rho={p}, projection={float(pure):.9f}, contraction={float(mixed):.9f}"
                )
    print("Verified 12 laws and every nonempty target cut.")
