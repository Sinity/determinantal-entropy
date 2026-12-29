"""Small independent rational checks for two-copies.tex. Run without -O."""
from fractions import Fraction as F
from itertools import product
from math import prod


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def variances(P, score, start, steps):
    assert all(min(row) >= 0 and sum(row) == 1 for row in P)
    law = [int(i == start) for i in range(len(P))]
    for _ in range(steps + 1):
        yield dot(law, [x*x for x in score]) - dot(law, score)**2
        law = [dot(law, col) for col in zip(*P)]


def four():
    r = F(77, 120)
    P = [[r, 0, F(1, 40), F(1, 3)], [0, r, F(1, 40), F(1, 3)],
         [F(1, 4), F(1, 4), F(1, 2), 0],
         [F(10, 117), F(10, 117), 0, F(97, 117)]]
    f = [1, -1, 0, 0]
    pi = [F(1, 6), F(1, 6), F(1, 60), F(13, 20)]
    assert sum(pi) == 1 and dot(pi, f) == 0
    assert [dot(row, f) for row in P] == [r*x for x in f]
    for i, j in product(range(4), repeat=2):
        assert pi[i]*P[i][j] == pi[j]*P[j][i]
    assert list(variances(P, f, 2, 3)) == [0, F(1, 2), F(137, 240), F(590831, 1123200)]
    for x in (0, F(1, 2), r, 1):
        q = x*x - F(4543, 4680)*x + F(1063, 4680)
        det = ((x-r)*(x-P[2][2])*(x-P[3][3])
               - P[0][2]*2*P[2][0]*(x-P[3][3])
               - P[0][3]*2*P[3][0]*(x-P[2][2]))
        assert det == (x-1)*q
    print("four-state moments, balance and characteristic polynomial OK")


states = list(product((1, -1), repeat=3))


def cube(law, coeffs, formula):
    P = [[law[tuple(a*b for a, b in zip(x, y))] for y in states] for x in states]
    assert P[0][0] >= F(1, 2)
    values = list(variances(P, [dot(coeffs, x) for x in states], 0, 40))
    assert values == [formula(t) for t in range(41)]
    return values


def signs():
    r = F(4, 5)
    b = r*r
    masses = {(): 141, (0,): 20, (1,): 19, (2,): 19, (1, 2): 1}
    law = {x: F(masses.get(tuple(i for i in range(3) if x[i] == -1), 0), 200)
           for x in states}
    assert [sum(p*prod(x[i] for i in indices) for x, p in law.items())
            for indices in [(0,), (1,), (2,), (0, 1), (0, 2), (1, 2), (0, 1, 2)]] == [
                r, r, r, F(3, 5), F(3, 5), F(31, 50), F(21, 50)]
    for s in (F(3, 5), F(31, 50)):
        assert -F(1, 10) <= 1-(1-s)*s/((1-b)*b) <= 0
    cube(law, [-2, 1, 1], lambda t: 6 + 2*F(31, 50)**t - 8*F(3, 5)**t)
    for r in (F(4, 5), F(9, 10), F(99, 100)):
        b = r*r
        s = (b+r)/2
        c = (s-b)/(1-b)
        for j in (1, 2):
            law = {}
            for x in states:
                p = [(1+r*z)/2 for z in x]
                law[x] = (1-c)*prod(p) + c*(x[0] == x[j])*p[0]*p[3-j]
            assert min(law.values()) > 0
            k = 2 if j == 1 else -4
            cube(law, [1, 1, -2], lambda t: 6 + k*s**t - (6+k)*b**t)
    print("seven sign walks, direct running laws through time 40 OK")


if __name__ == "__main__":
    assert __debug__
    four()
    signs()
