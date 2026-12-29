#!/usr/bin/env python3
# Copyright 2026 Sinity. SPDX-License-Identifier: Apache-2.0
"""Exact checks for Section 2 of "Merged Markov chains, a Markov-like system, moving averages and ruin". Standard library only, rational arithmetic.

cost(P, w, i) is the long-run average expected cost from state i, that is w times the Cesaro limit of the rows of P^t.
"""
import itertools
import random
from fractions import Fraction as F


def classes(P):
    n = len(P)
    reach = [[P[i][j] > 0 or i == j for j in range(n)] for i in range(n)]
    for k in range(n):
        for i in range(n):
            if reach[i][k]:
                for j in range(n):
                    if reach[k][j]:
                        reach[i][j] = True
    comp = {}
    for i in range(n):
        comp.setdefault(frozenset(j for j in range(n) if reach[i][j] and reach[j][i]), None)
    closed = [c for c in comp if all(P[i][j] == 0 for i in c for j in range(n) if j not in c)]
    return closed


def solve(A, b):
    """Gaussian elimination over the rationals, A square and invertible."""
    n = len(A)
    M = [row[:] + [b[i]] for i, row in enumerate(A)]
    for c in range(n):
        p = next(r for r in range(c, n) if M[r][c] != 0)
        M[c], M[p] = M[p], M[c]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c] / M[c][c]
                M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return [M[i][n] / M[i][i] for i in range(n)]


def stationary(P, c):
    c = sorted(c)
    k = len(c)
    # pi (P - I) = 0 on the class, sum pi = 1
    A = [[P[c[j]][c[i]] - (i == j) for j in range(k)] for i in range(k - 1)] + [[F(1)] * k]
    b = [F(0)] * (k - 1) + [F(1)]
    return dict(zip(c, solve(A, b)))


def cost(P, w, i):
    n = len(P)
    closed = classes(P)
    g = {c: sum(p * w[x] for x, p in stationary(P, c).items()) for c in closed}
    rec = {x: c for c in closed for x in c}
    trans = [x for x in range(n) if x not in rec]
    if i in rec:
        return g[rec[i]]
    # absorption: h = P h on transient states, h = g on recurrent states
    idx = {x: k for k, x in enumerate(trans)}
    A = [[(x == y) - P[x][y] for y in trans] for x in trans]
    b = [sum(P[x][y] * g[rec[y]] for y in range(n) if y in rec) for x in trans]
    return solve(A, b)[idx[i]]


def merge(P, w, R, r, i):
    """Merge the set R into r: incoming transitions to R go to r, the other states of R are erased."""
    keep = [x for x in range(len(P)) if x not in R or x == r]
    pos = {x: k for k, x in enumerate(keep)}
    Q = [[F(0)] * len(keep) for _ in keep]
    for x in keep:
        for y in range(len(P)):
            Q[pos[x]][pos[r if y in R else y]] += P[x][y]
    start = r if i in R else i
    return cost(Q, [w[x] for x in keep], pos[start])


def random_chain(rng, n):
    P = []
    for i in range(n):
        support = rng.sample(range(n), rng.randint(1, min(n, 3)))
        weights = [rng.randint(1, 4) for _ in support]
        row = [F(0)] * n
        for j, a in zip(support, weights):
            row[j] = F(a, sum(weights))
        P.append(row)
    return P


def main():
    rng = random.Random(2026)
    tested = strict = transient_pairs = 0
    for trial in range(4000):
        n = rng.randint(2, 6)
        P = random_chain(rng, n)
        w = [rng.randint(0, 9) for _ in range(n)]
        i = rng.randrange(n)
        k = rng.randint(2, min(3, n))
        R = rng.sample(range(n), k)
        c = cost(P, w, i)
        merged = [merge(P, w, R, r, i) for r in R]
        assert min(merged) <= c <= max(merged), (P, w, R, i)
        tested += 1
        strict += min(merged) < c < max(merged)
        closed = classes(P)
        if k == 2 and not any(x in cl for cl in closed for x in R):
            transient_pairs += 1
    print(f"{tested} random chains: the cost always lies between the least and the largest cost after merging")
    print(f"{strict} cases strictly between, {transient_pairs} cases with two transient merged states")

    # periodic example: costs are Cesaro limits
    P = [[F(0), F(1)], [F(1), F(0)]]
    assert cost(P, [0, 2], 0) == 1 and merge(P, [0, 2], [0, 1], 0, 0) == 0 and merge(P, [0, 2], [0, 1], 1, 0) == 2
    print("periodic two-state chain: cost 1, merged costs 0 and 2")


if __name__ == "__main__":
    main()
