"""Exact lower certificate. Standard library only, no float comparisons."""
from fractions import Fraction as Q
import itertools

M = (-1, 18, -48, 8, 128, -96, 64)  # low degrees first
half = Q(1, 2)


def need(ok):
    if not ok:
        raise ValueError("certificate failure")


def evaluate(c, x):
    s = 0
    for v in reversed(c):
        s = x*s + v
    return s


lo = Q("0.067390587300748527223538076293038133682999823688653113284320")
hi = lo + Q(1, 10**60)
need(evaluate(M, lo) < 0 < evaluate(M, hi))
need(0 < lo < hi < Q(7, 100))


class R:
    """Q[x]/(M). Division only after checking a multiplicative inverse."""
    def __init__(self, x):
        if isinstance(x, R):
            self.c = x.c
            return
        c = list(map(Q, x if isinstance(x, (list, tuple)) else [x]))
        while len(c) > 6:
            t = c.pop()/M[-1]
            for i in range(6):
                c[-6+i] -= t*M[i]
        self.c = tuple(c + [Q(0)]*(6-len(c)))

    def __add__(self, y):
        return R([u+v for u, v in zip(self.c, R(y).c)])

    __radd__ = __add__

    def __neg__(self):
        return R([-v for v in self.c])

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return y + (-self)

    def __mul__(self, y):
        c = [Q(0)]*11
        d = R(y).c
        for i, u in enumerate(self.c):
            for j, v in enumerate(d):
                if u and v:
                    c[i+j] += u*v
        return R(c)

    __rmul__ = __mul__

    def zero(self):
        return not any(self.c)

    def positive(self):
        return sum(u*(lo if u > 0 else hi)**i for i, u in enumerate(self.c)) > 0

    def inverse(self):
        cols = [(self*R([0]*i+[1])).c for i in range(6)]
        rows = [list(row)+[Q(i == 0)] for i, row in enumerate(zip(*cols))]
        for i in range(6):
            k = next(k for k in range(i, 6) if rows[k][i])
            rows[i], rows[k] = rows[k], rows[i]
            rows[i] = [v/rows[i][i] for v in rows[i]]
            for j in range(6):
                if i != j:
                    rows[j] = [t-rows[j][i]*v for t, v in zip(rows[j], rows[i])]
        u = R([r[-1] for r in rows])
        need((u*self-1).zero())
        return u


def determinant(cols):
    if len(cols) == 1:
        return cols[0][0]
    return sum((-1)**i * col[0] *
               determinant([t[1:] for j, t in enumerate(cols) if j != i])
               for i, col in enumerate(cols))


def check():
    a, b = R([0, 1]), half
    p = (a*a-a*half+Q(3, 4))*half
    c = (8*p*p).inverse()
    for v in (p-Q("0.36042309880318277"), Q("0.36042309880318278")-p, c, 1-c):
        need(v.positive())
    print("0.36042309880318277 < density < 0.36042309880318278")

    A = [[a, R(0)], [R(0), R(b)]]
    J = [[p*(1-c), p*c]]*2
    ij = tuple(itertools.product(range(2), repeat=2))
    U = [None, [[R(0)]*2]*2, A]+[J]*12
    F = [None]
    zeros = []
    for n in range(1, 15):
        f = [[U[n][i][j] - sum(F[h][i][k]*U[n-h][k][j]
              for h in range(1, n) for k in range(2))
              for j in range(2)] for i in range(2)]
        F.append(f)
        for i, j in ij:
            if f[i][j].zero():
                zeros.append((n, i, j))
            else:
                need(f[i][j].positive())
    need(zeros == [(1, i, j) for i, j in ij] +
         [(2, 0, 1), (2, 1, 0), (5, 1, 1), (6, 1, 1),
          (7, 0, 1), (7, 1, 0), (11, 1, 1)])
    print("exact zeros", zeros)
    # x^5 = sum rec[j] x^j modulo reversed denominator.
    rec = [a*b-p*((1-c)*b+c*a), -a*b, a+b-p, -a-b, R(1)]
    V = [[R(int(i == j)) for j in range(5)] for i in range(5)]
    for n in range(5, 15):
        V.append([sum(x*v[j] for x, v in zip(rec, V[-5:])) for j in range(5)])
    K = [0, 1, 3, 4, 9]
    cols = [V[i] for i in K]
    d = determinant(cols)
    weights = [determinant(cols[:i]+[V[14]]+cols[i+1:]) for i in range(5)]
    if (-d).positive():
        d, weights = -d, [-x for x in weights]
    need(d.positive() and all(x.positive() for x in weights))
    for j in range(5):
        need((d*V[14][j]-sum(v[j]*w for v, w in zip(cols, weights))).zero())
    print("positive recurrence for shift 14 with offsets", K)


if __name__ == "__main__":
    check()
