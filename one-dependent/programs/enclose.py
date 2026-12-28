"""Independent rational check of the optimizer and the two-block constant."""
from fractions import Fraction as Q
from math import comb, factorial

S = 10**40
N, H = 24, 96  # interpolate at N+1 nodes, with spacing 1/H


def decay(x):
    """Integer bounds on S exp(-x) by a positive series and reciprocation."""
    assert 0 <= x <= 112
    n, d = x.numerator, 16*x.denominator
    a = b = lo = hi = S
    for k in range(1, 81):
        a = a*n // (d*k)
        b = -((-b*n) // (d*k))
        lo += a
        hi += b
    # x/16 <= 7. The entire tail is smaller than the last included term.
    return S**17 // (hi+b)**16, -((-S**17) // lo**16)


def weights():
    """Integrals of the cardinal polynomials on [0,N] in mesh coordinates."""
    out = []
    for i in range(N+1):
        poly, den = [1], 1
        for j in range(N+1):
            if i != j:
                poly = [a-j*b for a, b in zip([0]+poly, poly+[0])]
                den *= i-j
        out.append(sum(Q(v*N**k, den*k) for k, v in enumerate(poly, 1)))
    for k in range(N+1):
        assert sum(v*i**k for i, v in enumerate(out)) == Q(N**(k+1), k+1)
    return out


def moments(t, direction):
    assert Q(3, 2) <= t <= Q(151, 100)
    # Twice the integral over [0,16]. Cauchy estimates bound the interpolation error, e^(-4x) the tail.
    assert 16*H % N == 0
    grid = [Q(0)] * (16*H+1)
    coeff = weights()
    for start in range(0, 16*H, N):
        for i, w in enumerate(coeff):
            grid[start+i] += 2*w/H
    error = 32*4*17**2 * Q(factorial(N), H**(N+1)) + Q(1, 10**24)
    assert error < Q(1, 10**20)
    l0 = l2 = -error
    h0 = h2 = error
    for i, weight in enumerate(grid):
        x = Q(i, H)
        a, b = decay(x + x*x/(2*t))
        c, d = decay(2*x)
        lo = 2*a*S // (S+d)
        hi = -((-2*b*S) // (S+c))
        if weight < 0:
            lo, hi = hi, lo
        l0 += weight*lo/S
        h0 += weight*hi/S
        l2 += weight*lo*x*x/S
        h2 += weight*hi*x*x/S
    low, high = l2-t*(t-1)*h0, h2-t*(t-1)*l0
    assert 0 < l0 <= h0 and low <= high
    assert (low > 0 if direction == 1 else high < 0)
    print("t =", t, "derivative numerator x 10^18 in", low*10**18//1, -(-high*10**18//1))
    return l0, h0


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    a, b = Q("1.50833062878638"), Q("1.50833062878639")
    left = moments(a, 1)[0]
    right = moments(b, -1)[1]
    # ln(2) = sum 2^-k/k, pi = 6 asin(1/2), with geometric majorants.
    log = sum(Q(1, k*2**k) for k in range(1, 101))
    pi = sum(Q(3*comb(2*k, k), (2*k+1)*16**k) for k in range(60))
    lower = a*Q(decay(b)[0], S)*left**2 / (8*(pi+Q(4, 4**60))*(log+Q(1, 2**100))**2)
    upper = b*Q(decay(a)[1], S)*right**2 / (8*pi*log**2)
    assert Q("0.345897656431")**2 < lower <= upper < Q("0.345897656432")**2
    print("0.345897656431 < C* < 0.345897656432")


if __name__ == "__main__":
    main()
