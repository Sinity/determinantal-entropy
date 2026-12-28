"""An exact first failure at gap count 17. No gap length truncation."""
from fractions import Fraction as Q
from verify import denominator, recurrence, require
from independent import apply, combine, det

S = 10**6
p = 361270
a = [13387, 134610, 494013]
w = [14257, 30506, 955237]
A = [[x*S*int(i == j) for j in range(3)] for i, x in enumerate(a)]
J = [[p*y for y in w]]*3
grid = 10**14


def hull(points):
    def chain(vertices):
        out = []
        for v in vertices:
            while len(out) >= 2 and det(out[-2], out[-1], v) <= 0:
                out.pop()
            out.append(v)
        return out
    pts = sorted(points)
    require(len(pts) >= 3, "degeneracy")
    R = chain(pts)[:-1]+chain(reversed(pts))[:-1]
    require(len(R) >= 3, "collinear")
    return R


def check():
    require(sum(w) == S and min(w) > 0, "weights")
    D = denominator(Q(p, S), [[Q(x, S*S) for x in row] for row in A],
                    [Q(x, S) for x in w])
    recurrence(D, 60, [3, 19, 20, 21, 26, 32, 33], (Q(1, 4), 18))
    # Integer S^k F_k, followed by positive multiples of the differences.
    zero = [[0]*3]*3
    F = [zero, zero, A, combine(J, J, S, 0)]
    for k in range(4, 61):
        T = combine(F[-2], F[-3], 1, -S)
        U = [apply(v, A) for v in T]
        V = [apply(v, J) for v in F[-3]]
        F.append(combine(combine(F[-1], U, S, -1), V, 1, -S))
    generators = F[2:]+[combine(F[k+1], F[k], 4, -S) for k in range(42, 60)]
    rays = [w]
    for depth in range(1, 9):
        points = set()
        for G in generators:
            for r in rays:
                v = apply(r, G)
                m = sum(v)
                require(m > 0, ("mass", depth))
                i, j = (x*grid//m for x in v[:2])
                for x in (i, i+1):
                    for y in (j, j+1):
                        points.add((x, y, grid-x-y))
        rays = hull(points)
        for u in rays:
            for v in rays:
                require(sum(u[i]*v[i]*w[i-1]*w[i-2] for i in range(3)) > 0,
                        ("pair", depth))
        print("passed", 2*depth, "gaps, outer vertices", len(rays))
    word = [12, 2, 7, 5, 2, 12, 2, 2, 6, 2, 2, 12, 2, 5, 7, 2, 12]
    r = w
    for gap in word:
        r = apply(r, F[gap])
    require(sum(r) < 0 and len(word) == 17, "negative product")
    print("negative gap word", word)


if __name__ == "__main__":
    check()
