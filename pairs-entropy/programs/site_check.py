# SPDX-License-Identifier: Apache-2.0
"""Numerical check of Theorem 2 and of the leading term in Theorem 4 on the line (not part of the proof).

The entropy per site is approximated by H(X_1..X_n) - H(X_1..X_{n-1}), which decreases to it.
"""
import math

import numpy as np


def h(x):
    return 0.0 if x < 1e-15 or x > 1 - 1e-15 else -x * math.log(x) - (1 - x) * math.log(1 - x)


def block_entropy(k):
    todo, total = [(1.0, k)], 0.0
    while todo:
        w, m = todo.pop()
        if len(m) == 0:
            total -= w * math.log(w)
            continue
        x = m[0, 0].real
        for p, z in ((x, -1 / max(x, 1e-300)), (1 - x, 1 / max(1 - x, 1e-300))):
            if w * p > 1e-16:
                todo.append((w * p, m[1:, 1:] + z * np.outer(m[1:, 0], m[0, 1:])))
    return total


def pair(q, d):
    joint = (q * q - d, q * (1 - q) + d, q * (1 - q) + d, (1 - q) ** 2 - d)
    return 2 * h(q) + sum(u * math.log(u) for u in joint if u > 1e-300)


def test(q, coeff, n=12):
    """symbol q + sum over k of coeff[k] e(kx) + conjugate"""
    c = np.zeros(n + 1, complex)
    c[1 : 1 + len(coeff)] = coeff
    x = np.arange(4096) / 4096
    g = q + 2 * sum((a * np.exp(2j * np.pi * k * x)).real for k, a in enumerate(coeff, 1))
    assert g.min() >= 0 and g.max() <= 1
    k = np.array([[q if i == j else (c[i - j] if i > j else c[j - i].conjugate()) for j in range(n)] for i in range(n)])
    loss = h(q) - block_entropy(k) + block_entropy(k[1:, 1:])
    v, four = q * (1 - q), 2 * sum(abs(a) ** 4 for a in coeff)
    iota = sum(pair(q, abs(a) ** 2) for a in coeff)
    assert four / v <= iota + 1e-12 and iota <= four / (2 * v * v) + 1e-12 and iota <= loss + 1e-9
    return four / v, iota, loss


rng = np.random.default_rng(2)
worst = 0
for _ in range(20):
    q = rng.uniform(0.2, 0.8)
    a = rng.normal(size=3) + 1j * rng.normal(size=3)
    a *= rng.uniform(0.2, 1) * min(q, 1 - q) / (2 * abs(a).sum())
    low, iota, loss = test(q, a)
    worst = max(worst, loss / iota)
print(f"20 symbols: rho/v <= iota <= loss, largest loss/iota = {worst:.3f}")
for t in (0.4, 0.2, 0.1):
    a = [t * math.sin(math.pi * k / 2) / (math.pi * k) * (1 - k / 8) for k in range(1, 8)]
    low, iota, loss = test(0.5, a)
    lead = 4 * 2 * sum(abs(x) ** 4 for x in a)  # t^4 (E(a) - p^4) / (4 v^2) with v = 1/4
    print(f"t = {t}: loss / leading term = {loss / lead:.4f}, loss / iota = {loss / iota:.4f}")
