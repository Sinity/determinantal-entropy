"""Numerical check of Theorems 14 and 15 with 120 digits. Needs mpmath. Not part of the proofs."""
# Copyright 2026 Sinity. SPDX-License-Identifier: Apache-2.0
from mpmath import mp, mpf, sqrt, acos, cos, pi, nstr

mp.dps = 120


def first_negative(a, p, N):
    x, y, z = mpf(0), a, p  # f_1, f_2, f_3
    for n in range(4, N + 1):
        x, y, z = y, z, z - a*y + (a - p)*x
        if z < 0:
            return n
    return 0


def maximum(theta):
    """The vanishing gap at the maximum, tau, and the deficit over its leading term."""
    r = sqrt(1 - 1/theta)
    t = acos((1 - r)/(2*r))
    tau = 2*pi/t
    d = abs(tau - round(tau))
    lo, hi, N = mpf(0), r*(1 - r*r), int(3*tau) + 20
    for _ in range(330):
        p = (lo + hi)/2
        if first_negative(theta*p, p, N):
            hi = p
        else:
            lo = p
    deficit = (r*(1 - r*r) - lo)/(2/(81*pi)*(1 - d*d)*t**5)
    return first_negative(theta*hi, hi, N), tau, deficit


ratios = []
for theta in (mpf(4)/3, mpf('1.2'), mpf('1.14'), mpf('1.128'), mpf('1.1255')):
    n, tau, ratio = maximum(theta)
    print('theta', nstr(theta, 6), 'gap', n, 'tau', nstr(tau, 8), 'deficit/leading term', nstr(ratio, 8))
    assert abs(n - tau) < 1
    ratios.append(ratio)
assert all(x > y > 1 for x, y in zip(ratios, ratios[1:])) and ratios[-1] < 1.004

for k in (30, 60):
    lo, hi = k + mpf('.4'), k + mpf('.6')
    for _ in range(22):
        tau = (lo + hi)/2
        r = 1/(1 + 2*cos(2*pi/tau))
        if maximum(1/(1 - r*r))[0] <= k:
            lo = tau
        else:
            hi = tau
    ratio = (lo - k - mpf(1)/2)/(15/(256*pi)*(2*pi/lo)**3)
    print('switch from', k, 'to', k + 1, 'shift/leading term', nstr(ratio, 8))
    assert abs(ratio - 1) < 0.02
