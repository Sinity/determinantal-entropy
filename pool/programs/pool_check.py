#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright 2026 Sinity
"""Exact finite checks for "One discrete draw for a continuous determinantal process".

Rational arithmetic, standard library, Python 3.9 or later. The checks are not part of the proofs.
"""
import random
from fractions import Fraction as F
from itertools import combinations
from math import comb, factorial, pi, sqrt

if not __debug__:
    raise SystemExit("Run without -O so assertions are active.")


def mul(a, b):
    return [[sum(x*y for x, y in zip(r, c)) for c in zip(*b)] for r in a]


def solve(a, b):
    """Return (det a, a^-1 b), with None for a singular matrix a."""
    n, det = len(a), F(1)
    m = [list(r)+list(s) for r, s in zip(a, b)]
    for i in range(n):
        p = next((k for k in range(i, n) if m[k][i]), None)
        if p is None:
            return F(0), None
        if p != i:
            m[i], m[p], det = m[p], m[i], -det
        det *= m[i][i]
        m[i] = [x/m[i][i] for x in m[i]]
        for k in range(n):
            if k != i and m[k][i]:
                m[k] = [x-m[k][i]*y for x, y in zip(m[k], m[i])]
    return det, [r[n:] for r in m]


def det(a):
    return solve(a, [[] for _ in a])[0]


def eye(n):
    return [[F(i == j) for j in range(n)] for i in range(n)]


def subsets(m):
    return [s for k in range(m+1) for s in combinations(range(m), k)]


def top(b, v, s, q):
    """Coefficient of t^q in det (b + t v v^T)_s, by interpolation at t = 0, ..., len(s)."""
    n = len(s)
    ys = [det([[b[i][j]+t*sum(x*y for x, y in zip(v[i], v[j])) for j in s] for i in s]) for t in range(n+1)]
    if q > n:
        return F(0)
    _, c = solve([[F(t)**k for k in range(n+1)] for t in range(n+1)], [[y] for y in ys])
    assert all(c[k][0] == 0 for k in range(q+1, n+1))
    return c[q][0]


def conditional():
    """Lemma 4: the kernel P + C(I+C)^-1 gives the probabilities w_S / Z."""
    rng, done, empty = random.Random(1), 0, 0
    for m, q, k in [(3, 0, 2), (3, 1, 1), (4, 1, 2), (4, 2, 1), (4, 2, 3), (4, 3, 2), (2, 3, 1), (5, 2, 2)]:
        for trial in range(4):
            v = [[F(rng.randint(-3, 3)) for _ in range(q)] for _ in range(m)]
            if q == 2 and trial == 0:
                v = [[r[0], 2*r[0]] for r in v]
            g = [[F(rng.randint(-3, 3), 2) for _ in range(k)] for _ in range(m)]
            b = mul(g, list(zip(*g)))
            w = {s: top(b, v, s, q) for s in subsets(m)}
            z = sum(w.values())
            gram = mul(list(zip(*v)), v) if q else []
            full = q == 0 or det(gram) != 0
            assert (z > 0) == full and all(x >= 0 for x in w.values())
            if not full:
                empty += 1
                continue
            p = mul(v, solve(gram, list(zip(*v)))[1]) if q else [[F(0)]*m for _ in range(m)]
            r = [[x-y for x, y in zip(a, c)] for a, c in zip(eye(m), p)]
            c = mul(mul(r, b), r)
            ic = [[x+y for x, y in zip(a, d)] for a, d in zip(eye(m), c)]
            kern = [[x+y for x, y in zip(a, d)] for a, d in zip(p, mul(c, solve(ic, eye(m))[1]))]
            # Law of the discrete process from its correlations.
            minor = {s: det([[kern[i][j] for j in s] for i in s]) for s in subsets(m)}
            for s in subsets(m):
                prob = sum((-1)**(len(u)-len(s))*minor[u] for u in subsets(m) if set(s) <= set(u))
                assert prob == w[s]/z
            done += 1
    print("conditional law:", done, "random pools of full rank,", empty, "with dependent columns")


def counting():
    """Lemma 5 and the number of pairs in Lemma 6."""
    def fall(m, s):
        r = 1
        for i in range(s):
            r *= max(m-i, 0)
        return r
    for m in range(1, 60):
        for s in range(0, 70):
            assert 0 <= 1-F(fall(m, s), m**s) <= F(comb(s, 2), m)
    for m in range(1, 7):
        found = {}
        for s in subsets(m):
            for t in subsets(m):
                key = len(set(s) & set(t)), len(set(s)-set(t)), len(set(t)-set(s))
                found[key] = found.get(key, 0)+1
        for (r, a, b), n in found.items():
            assert n*factorial(r)*factorial(a)*factorial(b) == fall(m, r+a+b)
    print("collisions and pairs of sets: passed")


def examples():
    """Proposition 2, and the bound (1) for its last example: A = 1/2 and N <= 1."""
    for m in range(1, 201):
        law = [F(comb(m, k), 2**m) for k in range(m+1)]
        two = sum(p*F(k, m)*(1-F(k, m)) for k, p in enumerate(law))
        assert F(1, 4)-two == F(1, 4*m)
        none = sum(p*max(1-F(2*k, m), 0) for k, p in enumerate(law))
        gap = F(1, 2)-sum(p*F(2*k, m+2*k) for k, p in enumerate(law))
        assert F(1, 12*m) <= gap <= F(1, 2*m)
    print("examples: exact for m up to 200, empty output of the clipped projection times sqrt(2 pi m) at m = 200:",
          round(float(none)*sqrt(2*pi*m), 4))


if __name__ == "__main__":
    conditional()
    counting()
    examples()
    print("all checks passed")
