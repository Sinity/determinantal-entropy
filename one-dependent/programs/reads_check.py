#!/usr/bin/env python3
"""Checks for "The exact price of predicting from a few fresh reads".

Usage: python3 reads_check.py          runs all tests (standard library only)
The tests use floating point and small cases. They are not part of the proofs.
"""
import random
from functools import lru_cache
from itertools import combinations, product
from math import isclose, log2


def value(budgets, weights, cuts=False):
    """Largest total weight, by the recursion for D. Sites are 1, 2, ..., n.

    Intervals [i-w-1, i] are disjoint, or may share endpoints if cuts is true."""
    best = [0]
    for i, (w, c) in enumerate(zip(budgets, weights, strict=True), 1):
        left = i - w - 1
        best.append(max(best[-1], c + best[left if cuts else left - 1]) if left >= 1 else best[-1])
    return best[-1]


def search(budgets, weights, cuts=False):
    """The same number by trying all sets of sites."""
    spans = [(i - w - 1, i, c) for i, (w, c) in enumerate(zip(budgets, weights), 1) if i - w - 1 >= 1]
    ok = lambda s: all(x[1] <= y[0] if cuts else x[1] < y[0] for x, y in zip(s, s[1:]))
    return max(sum(x[2] for x in s) for k in range(len(spans) + 1) for s in combinations(spans, k) if ok(s))


def entropy(masses):
    total = sum(masses)
    return -sum(m * log2(m / total) for m in masses if m > 0)


def marginal(law, sites):
    out = {}
    for x, m in law.items():
        key = tuple(x[i] for i in sites)
        out[key] = out.get(key, 0) + m
    return out


def H(law, sites):
    return entropy(marginal(law, sites).values())


def excess(law, i, budget):
    """R_i(budget) for site i = 0, 1, ...: exhaustive search over all decision trees."""
    @lru_cache(None)
    def loss(words, unread, w):
        dist = {}
        for x in words:
            dist[x[i]] = dist.get(x[i], 0) + law[x]
        result = entropy(dist.values())
        for j in unread if w else ():
            parts = {}
            for x in words:
                parts.setdefault(x[j], []).append(x)
            result = min(result, sum(loss(tuple(p), tuple(k for k in unread if k != j), w - 1) for p in parts.values()))
        return result
    past = tuple(range(i))
    return loss(tuple(x for x in law if law[x] > 0), past, budget) - (H(law, past + (i,)) - H(law, past))


def profile(law, n):
    """R[b][w] for all sites and budgets, and r[a, b]."""
    R = [[excess(law, b, w) for w in range(b + 1)] for b in range(n)]
    return R, {(a, b): R[b][b - a - 1] - R[b][b - a] for b in range(n) for a in range(b)}


def information(law, n, left, right):
    return H(law, left) + H(law, right) - H(law, left + right)


def hidden(rng, n, q):
    """X_i is a random function of two neighbours in a line of independent biased symbols."""
    s = 2 if q == 3 else rng.choice([2, 3])
    prob = []
    for _ in range(n + 1):
        p = [rng.random() ** 2 + .02 for _ in range(s)]
        prob.append([x / sum(p) for x in p])
    f = [{y: rng.randrange(q) for y in product(range(s), repeat=2)} for _ in range(n)]
    law = {}
    for y in product(range(s), repeat=n + 1):
        m = 1
        for i, v in enumerate(y):
            m *= prob[i][v]
        x = tuple(f[i][y[i], y[i + 1]] for i in range(n))
        law[x] = law.get(x, 0) + m
    return law


def chain(n, q, family, noise):
    """The construction for cuts. With noise (1, 0, ...) and disjoint intervals it is the first one."""
    ends = {b: a for a, b in family}
    law = {(): 1.0}
    for j in range(n):
        new = {}
        for x, m in law.items():
            for v in range(q):
                p = noise[(v + sum(x[ends[j]:j])) % q] if j in ends else 1 / q
                if p:
                    new[x + (v,)] = m * p
        law = new
    return law


def families(n, cuts):
    spans = [(a, b) for b in range(n) for a in range(b)]
    for k in range(n + 1):
        for s in combinations(spans, k):
            if all((x[1] <= y[0] if cuts else x[1] < y[0]) for x, y in zip(s, s[1:])):
                yield s


def main():
    rng = random.Random(28)
    count = 0
    for n in range(8):
        for _ in range(400):
            budgets = [rng.randrange(4) for _ in range(n)]
            weights = [rng.randrange(6) for _ in range(n)]
            for cuts in (False, True):
                assert value(budgets, weights, cuts) == search(budgets, weights, cuts)
                count += 1
    for n in range(1, 30):
        for w in range(6):
            assert value([w] * n, [1] * n) == n // (w + 2)
            assert value([w] * n, [1] * n, True) == (n - 1) // (w + 1)
    assert value([0] * 4, [0, 3, 5, 3]) == 6
    print("recursion against search:", count, "inputs")

    tested = largest = 0
    for q, n, runs in ((2, 4, 250), (2, 5, 40), (3, 4, 40)):
        B = log2(q)
        for _ in range(runs):
            law = hidden(rng, n, q)
            for j in range(n):
                assert abs(information(law, n, tuple(range(j)), tuple(range(j + 1, n)))) < 1e-9
            R, r = profile(law, n)
            for (a, b), v in r.items():
                inner = tuple(range(a + 1, b))
                z = H(law, (a,) + inner) + H(law, inner + (b,)) - H(law, inner) - H(law, (a,) + inner + (b,))
                assert isclose(v, z, abs_tol=1e-9)
            for j in range(n):
                load = sum(v for (a, b), v in r.items() if a <= j <= b)
                assert load < B + 1e-9
                largest = max(largest, load / B)
            for _ in range(20):
                budgets = [rng.randrange(n) for _ in range(n)]
                weights = [rng.randrange(6) for _ in range(n)]
                total = sum(c * R[i][min(w, i)] for i, (w, c) in enumerate(zip(budgets, weights)))
                assert total < B * value(budgets, weights) + 1e-9
            tested += 1
    print("random one-dependent laws:", tested, "with largest load", round(largest, 4))

    for q, n, runs in ((2, 4, 150), (3, 3, 60)):
        B = log2(q)
        for _ in range(runs):
            mass = [rng.random() ** 4 for _ in range(q ** n)]
            law = {x: m / sum(mass) for x, m in zip(product(range(q), repeat=n), mass)}
            R, r = profile(law, n)
            cross = [information(law, n, tuple(range(j)), tuple(range(j, n))) for j in range(1, n)]
            for j in range(1, n):
                assert sum(v for (a, b), v in r.items() if a < j <= b) < cross[j - 1] + 1e-9
            for _ in range(20):
                budgets = [rng.randrange(n) for _ in range(n)]
                weights = [rng.randrange(6) for _ in range(n)]
                total = sum(c * R[i][min(w, i)] for i, (w, c) in enumerate(zip(budgets, weights)))
                assert total < max(cross) * value(budgets, weights, True) + 1e-9
                bound, before = 0, 0
                for j in range(n):
                    now = value(budgets[:j + 1], weights[:j + 1])
                    skip = information(law, n, tuple(range(j)), tuple(range(j + 1, n)))
                    bound, before = bound + (now - before) * (B + skip), now
                assert total < bound + 1e-9
    print("arbitrary laws: both bounds hold")

    made = 0
    for q, n in ((2, 4), (2, 5), (3, 4), (4, 3)):
        B = log2(q)
        full = [1] + [0] * (q - 1)
        soft = [.7] + [.3 / (q - 1)] * (q - 1)
        for cuts, noise in ((False, full), (True, full), (True, soft)):
            h = B - entropy(noise)
            for family in families(n, cuts):
                law = chain(n, q, family, noise)
                assert isclose(sum(law.values()), 1)
                R, r = profile(law, n)
                assert all(isclose(v, h if e in family else 0, abs_tol=1e-9) for e, v in r.items())
                for j in range(n):
                    left, right = tuple(range(j)), tuple(range(j + (not cuts), n))
                    assert information(law, n, left, right) < (h if cuts else 0) + 1e-9
                made += 1
    print("laws from the two constructions:", made)

    word = {}
    for s, t, w in product((0, 1), repeat=3):
        word[s, t, w, s ^ t, t ^ w] = 1 / 8
    assert all(abs(information(word, 5, (a,), (b,))) < 1e-9 for a, b in combinations(range(5), 2))
    assert isclose(excess(word, 3, 0) + excess(word, 4, 0), 2)
    print("all tests passed")


if __name__ == "__main__":
    main()
