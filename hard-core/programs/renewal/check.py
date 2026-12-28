"""Finite checks for the renewal paper. Python 3, standard library only."""
# Copyright 2026 Sinity. SPDX-License-Identifier: Apache-2.0
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Enable assertions")


def quartic(a):
    return 1 - 4*a + 4*a*a + 4*a**3 - 9*a**4


lo, hi = Q(45432, 100000), Q(45434, 100000)
assert quartic(lo) > 0 > quartic(hi)
for _ in range(40):
    mid = (lo + hi)/2
    if quartic(mid) > 0:
        lo = mid
    else:
        hi = mid
assert quartic(lo) > 0 > quartic(hi)
for a in (lo, hi):
    assert int(10**12 * (1 - 2*a + 3*a*a)/2) == 355293425804
print("density floor at scale 10^12:", 355293425804)


# Invert the renewal equation for theta=4/3 in Z[sqrt(321)].
# U(n) represents 128 u_n for positive n, as a pair of integers.
def U(n):
    return {1: (0, 0), 2: (132, -4)}.get(n, (99, -3))


def sign(x, y):
    # 321 is not a square.
    dominant = x if x*x > 321*y*y else y
    return (dominant > 0) - (dominant < 0)


assert (33-32*Q(472, 1000))**2 < 321 < (33-32*Q(471, 1000))**2
gaps = [(0, 0)]
tail = (1, 0)
for n in range(1, 51):
    x, y = (t*128**(n-1) for t in U(n))
    for j in range(1, n):
        c, d = gaps[j]
        e, h = U(n-j)
        x -= (c*e + 321*d*h)*128**(n-j-1)
        y -= (c*h + d*e)*128**(n-j-1)
    gaps.append((x, y))  # 128^n f_n
    tail = (128*tail[0] - x, 128*tail[1] - y)
    assert sign(*tail) > 0
    assert sign(x, y) == int(n not in (1, 6)), n
print("theta=4/3: only 6 vanishes in [2,50]")


# Spectral boundary r=A/B. The integers g_n = B^n f_n obey
# the rescaled cubic recurrence, since a=r and b=r^3.
for A, B, count in [(2, 5, 8), (17, 50, 25), (167, 500, 81), (1667, 5000, 256)]:
    g = [0, 0, A*B, A*(B*B - A*A)]
    for n in range(4, count+1):
        g.append(B*g[-1] - A*B*g[-2] + A**3*g[-3])
    assert min(g[2:-1]) > 0 and g[-1] < 0
    print("r =", Q(A, B), "first negative gap", count)
