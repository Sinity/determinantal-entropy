# SPDX-License-Identifier: Apache-2.0
"""Checks for the case of range one (not part of the proofs).

1. Lemma 9 and the sums S_n of Section 13 in exact fractions.
2. The stationary loss for cos^2(pi x) against both bounds in Theorem 4(c), floating point.
3. The example of Section 17 against the lower bound in Theorem 4(a), floating point.
"""
import itertools
import math
from fractions import Fraction as F


def runs(word):
    return [len(list(g)) for _, g in itertools.groupby(word)]


def word_probability(x, t2, word):
    """diagonal x, squared edges t2, all constant along the path"""
    total, y = F(1), x
    for bit in word:
        p = y if bit else 1 - y
        total *= p
        y = x - t2 / p if bit else x + t2 / p
    return total


checked = 0
for x, t in ((F(1, 2), F(1, 4)), (F(1, 2), F(6, 25)), (F(2, 5), F(1, 5)), (F(9, 20), F(1, 5)), (F(1, 10), F(1, 30))):
    for n in range(1, 11):
        total = F(0)
        for word in itertools.product((0, 1), repeat=n):
            q = word_probability(x, t * t, word)
            assert q >= t**n * math.prod(k + 1 for k in runs(word))
            total += q
            checked += 1
        assert total == 1
print(f"Lemma 9: {checked} words, exact")

N = 80
g = [F(0)] + [F(1, (k + 1) ** 3) for k in range(1, N)]
a = [F(0)] * N
for n in range(1, N):
    a[n] = g[n] + sum(g[k] * a[n - k] for k in range(1, n))
worst = max(2 * a[n] * (n + 1) ** 3 for n in range(1, N))
assert worst < 23
print(f"S_n (n+1)^3 <= {float(worst):.3f} for n < {N}, exact")


def information(diag, edges):
    """I(X_first; X_last | rest) for a real path kernel"""
    total = 0.0
    todo = [(1.0, diag[0], edges[0], diag[1], 1)]
    while todo:
        w, u, e, y, i = todo.pop()
        if i == len(diag) - 1:
            c = e * e
            cells = (u * y - c, u * (1 - y) + c, (1 - u) * y + c, (1 - u) * (1 - y) - c)
            prod = (u * y, u * (1 - y), (1 - u) * y, (1 - u) * (1 - y))
            total += w * sum(p * math.log(p / q) for p, q in zip(cells, prod) if p > 1e-15)
            continue
        for p, sign in ((y, -1), (1 - y, 1)):
            if p > 1e-14:
                todo.append((w * p, u + sign * e * e / p, e * edges[i] / p, diag[i + 1] + sign * edges[i] ** 2 / p, i + 1))
    return total


J = [information([0.5] * (n + 2), [0.25] * (n + 1)) for n in range(14)]
for w in range(0, 11, 2):
    loss = sum(J[w:])
    scaled = loss * 4**w * (w + 1) ** 3
    assert 1 / 32 <= scaled + 4.0 ** (w - 13) and scaled <= 31
    print(f"cos^2, w = {w:2}: loss * 4^w * (w+1)^3 = {scaled:.4f}")
for w in range(1, 14, 3):
    f = [(1 + min(j, w - j)) ** -2.0 for j in range(w + 1)]
    alpha = [0.0] + [f[i] / (f[i - 1] + f[i]) for i in range(1, w + 1)] + [1.0]
    edges = [math.sqrt((1 - alpha[i]) * alpha[i + 1]) / 2 for i in range(w + 1)]
    value = 4**w * information([0.5] * (w + 2), edges) / math.log(2)
    assert value > 0.1
    print(f"one block, w = {w:2}: 4^w * loss / log 2 = {value:.4f}")
