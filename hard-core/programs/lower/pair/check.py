# SPDX-License-Identifier: Apache-2.0
"""Sinity, How dense can a finitely dependent hard-core process be?, Section 7.
Exact rank-five certificate. Python 3.10+ standard library.
AI systems developed the construction and code under Sinity's direction.
"""
from fractions import Fraction
from hashlib import sha256
from itertools import permutations
from json import loads
from math import lcm, prod
from pathlib import Path

S = 10**12
SUPPORT = (0, 2, 3, 4, 5, 12, 13, 14, 20, 21, 25)
E = (1,)*5


def require(ok, label):
    if not ok:
        raise ValueError(label)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def solve(columns, rhs):
    """Solve M X = rhs exactly. Return a positive integer multiple of X."""
    n = len(columns)
    rows = list(zip(*columns, strict=True))
    a = [list(map(Fraction, r+v)) for r, v in zip(rows, rhs, strict=True)]
    for j in range(n):
        k = next(i for i in range(j, len(a)) if a[i][j])
        a[j], a[k] = a[k], a[j]
        a[j] = [x/a[j][j] for x in a[j]]
        for i, r in enumerate(a):
            if i != j and r[j]:
                a[i] = [x-r[j]*y for x, y in zip(r, a[j], strict=True)]
    require(not any(any(r) for r in a[n:]), 'inconsistent')
    d = lcm(*(x.denominator for r in a[:n] for x in r[n:]))
    return [[int(d*x) for x in r[n:]] for r in a[:n]]


def check(data):
    p, B, w = data['p'], data['A'], data['w']
    w = w+[S-sum(w)]
    require(361275780000 < p == 361275780001 < S and min(w) > 0, 'parameters')
    # B = S A. The Hankel entry q_(i+j) is multiplied by S^(1+i+j).
    q, x = [], E
    for _ in range(9):
        q.append(dot(w, x))
        x = [dot(r, x) for r in B]
    det = 0
    for perm in permutations(range(5)):
        inv = sum(x > y for i, x in enumerate(perm) for y in perm[i+1:])
        det += (-1)**inv * prod(q[i+j] for i, j in enumerate(perm))
    require(det < 0, 'run determinant')

    # Right recurrence. T[n] = S^n F_n, with p and w also stored times S.
    T = [None, [[0]*5]*5, [[S*x for x in r] for r in B], [[S*p*x for x in w]]*5]
    for n in range(4, 34):
        matrix = []
        for r, s, t in zip(T[n-1], T[n-2], T[n-3], strict=True):
            u = [x-S*y for x, y in zip(s, t, strict=True)]
            matrix.append([S*(b-dot(u, col)-p*sum(t)*v)
                           for b, col, v in zip(r, zip(*B, strict=True), w, strict=True)])
        T.append(matrix)

    def starts(i):
        return [v for m in T[i+1:i+4] for r in m for v in r]
    coeff = solve([starts(i) for i in SUPPORT], [(v,) for v in starts(30)])
    require(all(x > 0 for x, in coeff), 'shift signs')

    rays = data['rays']+[E]
    require(len(rays) == 286 and min(dot(w, r) for r in rays) > 0, 'generators')
    eye = [tuple(int(i == j) for j in range(5)) for i in range(5)]
    frames = []
    for f in data['frames']:
        require(len(f) == 4 and all(0 <= i < 285 for i in f), 'frame')
        frames.append(solve([E]+[rays[i] for i in f], eye))
    runs = data['runs']
    require(all(n > 0 and 0 <= f < len(frames) for n, f in runs), 'run')
    hints = (frames[f] for n, f in runs for _ in range(n))
    for k in range(2, 31):
        for i, r in enumerate(rays):
            image = [dot(row, r) for row in T[k]]
            coords = [dot(row, image) for row in next(hints)]
            require(coords[0] > 0 and (not any(coords[1:]) if k == 3 else min(coords) > 0),
                    ('coordinates', k, i))
    require(next(hints, None) is None, 'unused hints')
    print('p =', Fraction(p, S), 'rank five, 11 positive coefficients, 8294 images')


if __name__ == '__main__':
    raw = Path(__file__).with_name('witness.json').read_bytes()
    require(sha256(raw).hexdigest() ==
            '2a0473bf1a577588d8e1cb928423da16769b6532edaa3c2987fa6b932f6a37c9', 'digest')
    check(loads(raw))
