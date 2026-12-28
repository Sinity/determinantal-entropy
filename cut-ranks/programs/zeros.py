# SPDX-License-Identifier: Apache-2.0
"""Exact test of the bound on every word, Theorem 3, with all cut ranks and unequal prices.

Random real symmetric kernels 0 < K < diag(x) with rational entries and low cut ranks. For each
word on the window the program enumerates the zero set Z, all exterior words and all sets T.
"""

from fractions import Fraction as Q
from random import Random


def rank(rows):
    a = [list(r) for r in rows]
    r = 0
    for c in range(len(a[0]) if a else 0):
        p = next((i for i in range(r, len(a)) if a[i][c]), None)
        if p is None:
            continue
        a[r], a[p] = a[p], a[r]
        for i in range(r + 1, len(a)):
            if a[i][c]:
                f = a[i][c] / a[r][c]
                a[i] = [u - f * v for u, v in zip(a[i], a[r])]
        r += 1
    return r


def det(m):
    a, d = [list(r) for r in m], Q(1)
    for c in range(len(a)):
        p = next((i for i in range(c, len(a)) if a[i][c]), None)
        if p is None:
            return Q(0)
        if p != c:
            a[c], a[p], d = a[p], a[c], -d
        d *= a[c][c]
        for i in range(c + 1, len(a)):
            f = a[i][c] / a[c][c]
            a[i] = [u - f * v for u, v in zip(a[i], a[c])]
    return d


def projection(rows):
    """Projection onto the row space, by rational Gram-Schmidt."""
    n = len(rows[0])
    basis = []
    for v in rows:
        v = [Q(x) for x in v]
        for b in basis:
            c = sum(x * y for x, y in zip(v, b)) / sum(y * y for y in b)
            v = [x - c * y for x, y in zip(v, b)]
        if any(v):
            basis.append(v)
    return [
        [sum(b[i] * b[j] / sum(y * y for y in b) for b in basis) for j in range(n)]
        for i in range(n)
    ]


def check(n, e, rows, root, price, eps=Q(1, 500)):
    size, x = n + e, [s * s for s in root]
    p = projection(rows)
    kernel = [
        [root[i] * root[j] * ((1 - eps) * p[i][j] + (eps / 2 if i == j else 0)) for j in range(size)]
        for i in range(size)
    ]
    # Probability of the word with ones on the set `ones`: rows of K at ones, of I - K at zeros.
    law = [
        det([
            [kernel[i][j] if w >> i & 1 else (i == j) - kernel[i][j] for j in range(size)]
            for i in range(size)
        ])
        for w in range(1 << size)
    ]
    assert sum(law) == 1 and min(law) > 0
    sets = range(1 << n)
    cut = [
        rank([[kernel[i][j] for j in range(size) if j >= n or not t >> j & 1] for i in range(n) if t >> i & 1])
        for t in sets
    ]
    m = [min(cut[t] for t in sets if t & s == s) for s in sets]
    score = [price[j] * x[j] / (1 - x[j]) for j in range(n)]
    value = [sum(score[j] for j in range(n) if s >> j & 1) for s in sets]
    best = [max(value[i] for i in sets if i & z == i and m[i] == bin(i).count("1")) for z in sets]
    ratio = Q(0)
    for ones in sets:
        zeros, left = (1 << n) - 1 ^ ones, Q(0)
        for j in range(n):
            if not zeros >> j & 1:
                continue
            pairs = [(law[ones | 1 << j | h << n], law[ones | h << n]) for h in range(1 << e)]
            seen = [a / (a + b) for a, b in pairs]
            one, zero = sum(a for a, _ in pairs), sum(b for _, b in pairs)
            left += price[j] * (max(seen) - min(seen)) * (one + zero) / zero
        assert left <= best[zeros]
        if best[zeros]:
            ratio = max(ratio, left / best[zeros])
    return ratio


def main():
    rng, ratios = Random(28), []
    roots = [Q(1, 3), Q(1, 2), Q(3, 5), Q(4, 5), Q(9, 10)]
    for trial in range(120):
        n, e = rng.randint(1, 4), rng.randint(1, 2)
        k = rng.randint(1, n + e - 1)
        rows = [[rng.randint(-3, 3) for _ in range(n + e)] for _ in range(k)]
        if trial % 2:  # parallel columns and very unequal scales give small ranks and large ranges
            for r in rows:
                r[n - 1] = 2 * r[0]
            scale = [30 ** rng.randint(0, 2) for _ in range(n + e)]
            rows = [[a * b for a, b in zip(r, scale)] for r in rows]
        if not any(map(any, rows)):
            continue
        root = [rng.choice(roots) for _ in range(n)] + [rng.choice(roots + [Q(1)]) for _ in range(e)]
        ratios.append(check(n, e, rows, root, [Q(rng.randint(1, 5)) for _ in range(n)]))
    print(f"Verified every word of {len(ratios)} kernels. Largest ratio of the two sides: {float(max(ratios)):.6f}")


if __name__ == "__main__":
    main()
