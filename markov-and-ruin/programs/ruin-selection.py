#!/usr/bin/env python3
# Copyright 2026 Sinity. SPDX-License-Identifier: Apache-2.0
"""Checks for Section 5 of "Merged Markov chains, a Markov-like system, moving averages and ruin" (MO 401749).
Standard library only, fixed seeds, about ten seconds.

Claims V are d with probability 1-q and Pareto Y with P(Y > y) = sqrt(b/y), y >= b, otherwise.
Ruin time tau = min{n >= 1 : V_1 + ... + V_n > c n}  (u = 0).

1. Closed forms for E e^{-tY} and E Y e^{-tY}, against numerical integration.
2. Importance sampling under the exponential tilt with tilted mean c: for survivors to time n the average
   S_n/n sits just below c (n (c - S_n/n) stays bounded), and P(tau > n) r^{-n} decays only polynomially.
3. Monte Carlo of q^2 E tau and E exp(-t q^2 tau) for c > d as q -> 0, against (c-d)/(pi b) and
   2K/(K + sqrt(K^2 + 4(c-d)t)), K = sqrt(pi b), the transform of (2(c-d)/(pi b)) U N^2 (U uniform, N normal).
"""
import random
from math import erfc, exp, fsum, log, pi, sqrt


def lap(t, b):            # E e^{-tY}
    return exp(-t * b) - sqrt(pi * b * t) * erfc(sqrt(t * b))


def lap1(t, b):           # E Y e^{-tY}
    return sqrt(pi * b) / (2 * sqrt(t)) * erfc(sqrt(t * b))


def check_closed_forms():
    for b in (0.5, 1.0, 3.0):
        for t in (0.01, 0.3, 2.0):
            # integrate the density (sqrt(b)/2) y^{-3/2} on [b, inf) after y = b / u^2, u in (0, 1]: density becomes 1 du
            m = 200000
            us = [(i + 0.5) / m for i in range(m)]
            e0 = fsum(exp(-t * b / u ** 2) for u in us) / m
            e1 = fsum(b / u ** 2 * exp(-t * b / u ** 2) for u in us) / m
            assert abs(e0 - lap(t, b)) < 1e-6 and abs(e1 - lap1(t, b)) < 1e-4 * max(1, e1), (b, t)
    print("closed forms for E e^{-tY} and E Y e^{-tY} agree with quadrature")


def tilt(q, d, b, c):
    """theta with tilted mean c, and r = min rho."""
    def mean(t):
        L = (1 - q) * exp(-t * d) + q * lap(t, b)
        return ((1 - q) * d * exp(-t * d) + q * lap1(t, b)) / L
    lo, hi = 1e-12, 1.0
    while mean(hi) > c:
        hi *= 2
    for _ in range(200):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if mean(mid) > c else (lo, mid)
    t = (lo + hi) / 2
    return t, exp(t * c) * ((1 - q) * exp(-t * d) + q * lap(t, b))


def conditional_average(q=0.3, d=1.0, b=1.0, c=1.1, paths=4000, seed=1):
    t, r = tilt(q, d, b, c)
    L = (1 - q) * exp(-t * d) + q * lap(t, b)
    p_atom = (1 - q) * exp(-t * d) / L
    rng = random.Random(seed)

    def draw():
        if rng.random() < p_atom:
            return d
        while True:                      # Pareto, then accept with probability e^{-t(y-b)}
            y = b / (1 - rng.random()) ** 2
            if rng.random() < exp(-t * (y - b)):
                return y
    print(f"tilt for q={q}, d={d}, b={b}, c={c}: theta={t:.6f}, r={r:.6f}")
    print("     n    n^1.5 P(tau>n)/r^n    E[c - S_n/n | tau>n]    n*E[c - S_n/n | tau>n]")
    scaled = []
    for n in (10, 40, 160, 640):
        num = den = 0.0
        for _ in range(paths):
            w, alive = 0.0, True
            for _ in range(n):
                w += draw() - c
                if w > 0:
                    alive = False
                    break
            if alive:
                weight = exp(t * w)          # times r^n, which cancels in the conditional mean
                den += weight
                num += weight * (-w / n)
        gap = num / den
        print(f"  {n:4d}    {n ** 1.5 * den / paths:12.4f}          {gap:12.6f}            {n * gap:8.4f}")
        scaled.append(n * gap)
    assert scaled == sorted(scaled) and scaled[-1] < 3 / t     # c - S_n/n <= 3/(theta n)


def ruin_time(q, d=1.0, b=1.0, c=2.0, walks=40000, seed=2):
    """Between Pareto draws the reserve only grows when c > d, so ruin can only occur at a Pareto draw."""
    rng = random.Random(seed)
    a = c - d
    lq = log(1 - q)
    taus = []
    for _ in range(walks):
        w, n = 0.0, 0
        while True:
            g = 1 + int(log(1 - rng.random()) / lq)        # geometric on {1, 2, ...}
            n += g
            w += -a * (g - 1) + b / (1 - rng.random()) ** 2 - c
            if w > 0:
                taus.append(q * q * n)
                break
    m = fsum(taus) / walks
    sd = sqrt(fsum((x - m) ** 2 for x in taus) / (walks - 1))
    return m, sd / sqrt(walks), [fsum(exp(-t * x) for x in taus) / walks for t in TS]


TS = (0.5, 1.0, 2.0)


def limit_law(a, b):
    """The limit of q^2 tau is (2a/(pi b)) U N^2; its Laplace transform, by quadrature over U, equals 2K/(K + sqrt(K^2 + 4at))."""
    K = sqrt(pi * b)
    out = []
    for t in TS:
        s = 4 * a * t / (pi * b)
        m = 100000
        quad = fsum((1 + s * (i + 0.5) / m) ** -0.5 for i in range(m)) / m      # E (1 + sU)^(-1/2) = E exp(-s U N^2/2)
        closed = 2 * K / (K + sqrt(K * K + 4 * a * t))
        assert abs(quad - closed) < 1e-9
        out.append(closed)
    return out


def main():
    check_closed_forms()
    conditional_average()
    d, b, c = 1.0, 1.0, 2.0
    a = c - d
    lim = limit_law(a, b)
    print(f"ruin time, d={d}, b={b}, c={c}: limits q^2 E tau -> {a / (pi * b):.4f}, "
          + ", ".join(f"E exp(-{t} q^2 tau) -> {v:.4f}" for t, v in zip(TS, lim)))
    print("      q     q^2 E tau  (s.e.)     E exp(-t q^2 tau) for t = " + ", ".join(map(str, TS)))
    rows = []
    for q in (0.08, 0.04, 0.02, 0.01):
        m, se, lt = ruin_time(q, d, b, c)
        rows.append((m, lt))
        print(f"  {q:6.3f}    {m:.4f}   ({se:.4f})     " + "  ".join(f"{v:.4f}" for v in lt))
    (m1, l1), (m2, l2) = rows[-2], rows[-1]
    ext = [2 * m2 - m1] + [2 * y - x for x, y in zip(l1, l2)]
    print("  extrapolated 2 f(q/2) - f(q) from the last two rows: " + "  ".join(f"{v:.4f}" for v in ext))
    assert abs(ext[0] - a / (pi * b)) < 0.02 and all(abs(x - y) < 0.01 for x, y in zip(ext[1:], lim))


if __name__ == "__main__":
    main()
