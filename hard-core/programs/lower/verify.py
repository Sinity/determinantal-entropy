"""Verify rational gap certificates. Run with python3 -B verify.py."""
from fractions import Fraction as Q
import json
from pathlib import Path


def require(test, detail):
    if not test:
        raise ValueError(detail)


def mul(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def minus(a, b, scale=1):
    return [[x-scale*y for x, y in zip(u, v)] for u, v in zip(a, b)]


def eye(n):
    return [[Q(i == j) for j in range(n)] for i in range(n)]


def solve(a, b):
    n = len(b)
    rows = [r+[x] for r, x in zip(a, b)]
    for i in range(n):
        k = next(k for k in range(i, n) if rows[k][i])
        rows[i], rows[k] = rows[k], rows[i]
        rows[i] = [v/rows[i][i] for v in rows[i]]
        for j in range(n):
            if i != j:
                rows[j] = [u-rows[j][i]*v for u, v in zip(rows[j], rows[i])]
    return [r[-1] for r in rows]


def denominator(p, A, w):
    n = len(w)
    I = eye(n)
    B = I
    D = [Q(0)]*(2*n+2)
    D[:2] = [Q(1), Q(-1)]
    for k in range(1, n+1):
        D[2*k+1] += p*sum(mul([w], B)[0])
        T = mul(A, B)
        d = sum(T[i][i] for i in range(n))/k
        D[2*k] += d
        D[2*k+1] -= d
        B = minus([[d*u for u in row] for row in I], T)
    require(not any(any(row) for row in B), "adjugate termination")
    return D


def recurrence(D, length, support, difference):
    d = len(D)-1
    require(len(support) == d and all(0 <= j < length for j in support), "offsets")
    V = eye(d)
    for k in range(d, length+1):
        V.append([-sum(D[i]*V[k-i][j] for i in range(1, d+1)) for j in range(d)])
    target = V[length]
    if difference:
        c, l = difference
        require(c > 0 and length >= l+2 and max(support) <= 2*l, "difference")
        W = [minus([V[i+1]], [V[i]], c)[0] for i in range(l+1)]
        target = W[l]
        V = V[:l+1]+W[:l]
    M = [[V[i][j] for i in support] for j in range(d)]
    weights = solve(M, target)
    require(min(weights) > 0, "recurrence sign")
    require(mul([weights], [V[i] for i in support])[0] == target, "reduction")
    return weights


def cross(u, v):
    return [u[i-2]*v[i-1]-u[i-1]*v[i-2] for i in range(3)]


def cone(data, w):
    if "rays" not in data:
        return eye(len(w)), eye(len(w))
    R = [[Q(x, data["scale"]) for x in xy] for xy in data["rays"]]
    require(len(w) == 3 and all(len(r) == 2 for r in R), "dimension")
    R = [r+[1-sum(r)] for r in R]
    H = [cross(r, R[(i+1) % len(R)]) for i, r in enumerate(R)]
    HT = list(zip(*H))
    for i, row in enumerate(mul(R, HT)):
        for j, a in enumerate(row):
            require(a == 0 if i in (j, (j+1) % len(R)) else a > 0, "edge")
    require(min(mul([w], HT)[0]) > 0, "initial ray")
    return R, HT


def verify(data):
    n, scale, length, support = (data[key] for key in ("n", "scale", "length", "support"))
    v = [Q(x, scale) for x in data["parameters"]]
    require(len(v) == n*n+n, "size")
    p = v[0]
    A = [v[1+i*n:1+i*n+n] for i in range(n)]
    w = v[1+n*n:]
    w.append(1-sum(w))
    require(0 < p <= 1 and min(w) > 0, "reset")
    J = [[p*x for x in w]]*n
    D = denominator(p, A, w)
    difference = data.get("difference")
    if difference:
        difference = Q(difference[0]), difference[1]
    weights = recurrence(D, length, support, difference)
    R, HT = cone(data, w)
    zero = [[Q(0)]*n for i in range(n)]
    F = [zero, zero, A, J]
    # Compare coefficients in (I-F)(1-z)U = (1-z)I.
    for k in range(4, length+1):
        F.append(minus(minus(F[-1], mul(minus(F[-2], F[-3]), A)), mul(F[-3], J)))
    for k in range(1, length+1):
        G = mul(mul(R, F[k]), HT)
        require(min(map(min, G)) >= 0, ("return", k))
        if difference and k > length-difference[1]:
            require(min(map(min, minus(G, prev, difference[0]))) >= 0, ("step", k))
        prev = G
    # A nonsingular Hankel minor certifies the required linear dimension.
    row, q = w, []
    for _ in range(2*n-1):
        q.append(sum(row))
        row = mul([row], A)[0]
    H = [q[i:i+n] for i in range(n)]
    solve(H, q[:n])  # elimination requires every pivot
    print("density", p, "Hankel rank", n, "rays", len(R), "prefix", length,
          "difference", difference, "offsets", support)
    return p, A, w, D, weights, F


if __name__ == "__main__":
    for data in json.loads(Path(__file__).with_name("certificates.json").read_text()):
        verify(data)
