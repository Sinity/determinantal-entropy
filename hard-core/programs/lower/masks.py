"""Finite check of the signed replacement identity, including shared buffers."""
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import prod


def check(ok):
    if not ok:
        raise ArithmeticError("mask test")


def hard(k):
    return [v for v in product((0, 1), repeat=k) if all(x+y < 2 for x, y in zip(v, v[1:]))]


@cache
def raw(v):
    # X_i = B_i(1-B_{i+1}) for iid fair bits.
    a, b = 1, 1
    for bit in v:
        a, b = (b, 0) if bit else (a, a+b)
    return Q(a+b, 2**(len(v)+1))


@cache
def observed(v, L=(), R=()):
    # Sum over the latent exact word. Force a failed first/second mask on L/R.
    ans = 0
    for x in hard(len(v)):
        prob = raw(x)
        for i, bit in enumerate(v):
            d = (i in L)+(i in R)
            if d:
                prob *= Q(0 if bit else 1, 2**d)
            elif x[i]:
                prob *= Q(1 if bit else 3, 4)
            elif bit:
                prob = 0
                break
        ans += prob
    return ans


def defect(n):
    return Q((-1)**n, 19**(n+1)) if n else 0


def direct(v):
    total = 0
    for x in hard(len(v)):
        if any(u > t for u, t in zip(v, x)):
            continue
        indices = [i for i, t in enumerate(x) if t]
        sizes = []
        last = -3
        for i in indices:
            if i-last == 2:
                sizes[-1] += 1
            else:
                sizes.append(1)
            last = i
        # A run of k descents has probability 4^-k before thinning.
        total += (-1)**(sum(x)-sum(v))*prod(Q(1, 16**k)+defect(k-1) for k in sizes)
    return total


def families(v, start=0):
    yield ()
    for i in range(start, len(v)):
        for j in range(i+2, len(v), 2):
            if (any(v[i+1:j:2]) or any(v[max(0, i-2):i]) or any(v[j+1:j+3])):
                continue
            for tail in families(v, j+3):
                yield ((i, j),)+tail


def run(n=9):
    shared = count = 0
    for v in hard(n):
        total = 0
        for family in families(v):
            count += 1
            L, R = set(), set()
            factor = 1
            for i, j in family:
                L.update(range(max(0, i-2), i))
                R.update(range(j+1, min(n, j+3)))
                m = (j-i)//2
                segment = v[i:j+1]
                factor *= (-1)**(m+1-sum(segment))*defect(m)/observed(segment)
            shared += int(bool(L & R))
            total += factor*2**(len(L)+len(R))*observed(v, tuple(sorted(L)), tuple(sorted(R)))
        check(total == direct(v))
    check(shared > 0)
    print(len(hard(n)), "words,", count, "families,", shared, "with shared buffer")


if __name__ == "__main__":
    run()
