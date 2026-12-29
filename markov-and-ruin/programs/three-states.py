#!/usr/bin/env python3
# Copyright 2026 Sinity. SPDX-License-Identifier: Apache-2.0
"""Checks for Section 3 of "Merged Markov chains, a Markov-like system, moving averages and ruin". Needs sympy, numpy and scipy.

1. Exact: S + 1 and 1 - S at the eight vertices of the box of slopes are positive rational functions.
2. Exact: an example with four states and exactly three positive solutions (Groebner basis over Q).
3. Numerical: for random positive 3x3 matrices the fixed point is unique and the plain iteration converges from random starts.
"""
import itertools
import time

import numpy as np
import sympy as sp
from scipy.optimize import fsolve


def vertices():
    x, y, z = sp.symbols("x y z", positive=True)
    G1 = (-y / (y + z), z / (y + z))
    G2 = (-x / (x + z), z / (x + z))
    G3 = (-x / (x + y), y / (x + y))
    for g1, g2, g3 in itertools.product(G1, G2, G3):
        S = g1 * g2 - g1 * g3 + g2 * g3
        for expr in (S + 1, 1 - S):
            num, den = sp.fraction(sp.factor(sp.together(expr)))
            poly = sp.Poly(sp.expand(num), x, y, z)
            neg = [(m, c) for m, c in poly.terms() if c < 0]
            if neg:
                # the only negative terms are -xyz, dominated by three positive terms with product (xyz)^3 (AM-GM)
                assert neg == [((1, 1, 1), -1)], neg
                pos = {m: c for m, c in poly.terms() if c > 0}
                triple = [m for m in pos if m != (1, 1, 1)]
                assert any(sum(np.array(a) + np.array(b) + np.array(c)) == 9 and tuple(np.array(a) + np.array(b) + np.array(c)) == (3, 3, 3)
                           for a, b, c in itertools.combinations(triple, 3))
            assert sp.Poly(sp.expand(den), x, y, z).coeffs() and all(c > 0 for c in sp.Poly(sp.expand(den), x, y, z).coeffs())
    print("S+1 and 1-S are positive at the eight vertices (positive coefficients, or AM-GM for one -xyz term)")


def four_states():
    E = [[-1, -2, 1, -1], [1, 1, -1, 2], [2, 1, 0, -1], [0, 1, -2, -2]]
    n = 4
    p = sp.symbols("p1:5")
    A = [[sp.Rational(10) ** E[j][i] if i != j else 0 for i in range(n)] for j in range(n)]
    eqs = [sp.expand(p[i] * sum(p[j] for j in range(n) if j != i) - sum(p[j] * A[j][i] for j in range(n) if j != i))
           for i in range(n)]
    G = sp.groebner(eqs, *p, order="lex")
    *lin, last = G.exprs
    # shape position: p1, p2, p3 are polynomials in p4
    expr = {}
    for g in lin:
        v = [w for w in p[:3] if sp.degree(g, w) == 1]
        assert len(v) == 1 and all(sp.degree(g, w) == 0 for w in p[:3] if w != v[0])
        expr[v[0]] = sp.solve(g, v[0])[0]
    positive = []
    for r in sp.Poly(last, p[3]).real_roots():
        vals = [sp.N(expr[v].subs(p[3], r), 40) for v in p[:3]] + [sp.N(r, 40)]
        assert all(abs(sp.N(e.subs(dict(zip(p, vals))), 30)) < 1e-25 for e in eqs)
        if all(v > 1e-20 for v in vals):
            positive.append([float(v) for v in vals])
    assert len(positive) == 3
    print("four states, a_ji = 10^E[j][i] with E =", E)
    for s in positive:
        print("   positive solution", [round(v, 6) for v in s])


def numerics(seed=7, trials=1500):
    np.seterr(all="ignore")  # fsolve may try far points; only converged roots are used
    rng = np.random.default_rng(seed)
    B = np.ones((3, 3)) - np.eye(3)
    worst = 0.0
    for _ in range(trials):
        A = 10.0 ** rng.uniform(-4, 4, (3, 3))
        np.fill_diagonal(A, 0)
        g = lambda x: x - np.log((np.exp(x) @ A) / (np.exp(x) @ B))
        sols = []
        for _ in range(8):
            x, info, ier, msg = fsolve(g, rng.uniform(-10, 10, 3), full_output=True, xtol=1e-13)
            if ier == 1 and np.max(abs(g(x))) < 1e-9 and not any(np.max(abs(x - y)) < 1e-6 for y in sols):
                sols.append(x)
        assert len(sols) == 1
        for _ in range(3):
            p = 10.0 ** rng.uniform(-6, 6, 3)
            for _ in range(20000):
                q = (p @ A) / (p @ B)
                if np.max(abs(np.log(q / p))) < 1e-12:
                    break
                p = q
            assert np.max(abs(np.log(p) - sols[0])) < 1e-8
        # spectral radius of the iteration at the fixed point
        h = 1e-6
        J = np.array([(np.log((np.exp(sols[0] + e) @ A) / (np.exp(sols[0] + e) @ B))
                       - np.log((np.exp(sols[0] - e) @ A) / (np.exp(sols[0] - e) @ B))) / (2 * h) for e in np.eye(3) * h]).T
        worst = max(worst, max(abs(np.linalg.eigvals(J))))
    print(f"{trials} random 3x3 matrices: one positive fixed point, the iteration converged from 3 random starts each, "
          f"largest spectral radius {worst:.4f}")


if __name__ == "__main__":
    t = time.time()
    vertices()
    four_states()
    numerics()
    print("seconds:", round(time.time() - t))
