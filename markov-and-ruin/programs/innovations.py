#!/usr/bin/env python3
# Copyright 2026 Sinity. SPDX-License-Identifier: Apache-2.0
"""Numerical illustration for Section 4 of "Merged Markov chains, a Markov-like system, moving averages and ruin". Needs numpy.

For finitely supported a, the best filter b supported on [-n, n] minimizes ||g(b) - delta_0||_2 with g_m = sum_k b_k a_{m+k}.
The theorem says that the minimum tends to 0 whenever a is not zero. The proof does not use this program.
"""
import numpy as np


def error(a, n):
    a = np.asarray(a, float)
    J = len(a)
    ms = range(-n, J + n)      # g_m can be nonzero only for -n <= m < J+n
    ks = range(-n, n + 1)
    G = np.zeros((len(ms), len(ks)))
    for r, m in enumerate(ms):
        for c, k in enumerate(ks):
            if 0 <= m + k < J:
                G[r, c] = a[m + k]
    target = np.array([1.0 if m == 0 else 0.0 for m in ms])
    b, *_ = np.linalg.lstsq(G, target, rcond=None)
    return float(np.linalg.norm(G @ b - target))


def main():
    rng = np.random.default_rng(1)
    cases = {
        "1 - 2z (root inside the disc)": [1, -2],
        "1 - z (root on the circle)": [1, -1],
        "(1 - z)^2": [1, -2, 1],
        "z^3 (1 - z) (1 + 3z)": [0, 0, 0, 1, 2, -3],
        "random of degree 7": list(rng.normal(size=8)),
    }
    for name, a in cases.items():
        errs = [error(a, n) for n in (4, 16, 64, 256)]
        assert errs[-1] < errs[0] and errs[-1] < 0.25
        print(f"{name:32s}" + "  ".join(f"n={n}: {e:.4f}" for n, e in zip((4, 16, 64, 256), errs)))
    # explicit causal filter for X_t = e_t - e_{t-1}: error variance sigma^2/n
    for n in (4, 16, 64, 256):
        g = np.zeros(n + 1)
        for j in range(n):          # (1/n) sum_j (n-j) X_{t-j}
            g[j] += (n - j) / n
            g[j + 1] -= (n - j) / n
        g[0] -= 1
        assert abs(np.dot(g, g) - 1 / n) < 1e-12
    print("explicit filter (1/n) sum (n-j) X_{t-j} for 1 - z: squared error exactly 1/n")


if __name__ == "__main__":
    main()
