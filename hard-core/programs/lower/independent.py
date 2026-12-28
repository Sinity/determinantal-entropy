"""Second all-length replay via integer renewals and three matrix identities."""
import json
from fractions import Fraction
from pathlib import Path


def check(ok, *msg):
    if not ok:
        raise ArithmeticError(msg)


def apply(v, f):
    return [sum(a*b for a, b in zip(v, col)) for col in zip(*f)]


def combine(u, v, a, b):
    return [[a*x+b*y for x, y in zip(r, t)] for r, t in zip(u, v)]


def det(u, v, w):
    a, b, c = u
    d, e, f = v
    g, h, i = w
    return a*(e*i-f*h)+b*(f*g-d*i)+c*(d*h-e*g)


def relation(lhs, rhs):
    # Solve all equations at three consecutive indices, including all entries.
    basis = {}
    for equation in zip(*rhs, lhs):
        row = list(map(Fraction, equation))
        for i in range(len(rhs)):
            if not row[i]:
                continue
            if i in basis:
                row = [x-row[i]*y for x, y in zip(row, basis[i])]
            else:
                basis[i] = [x/row[i] for x in row]
                break
        else:
            check(not row[-1], "inconsistent")
    c = [0]*len(rhs)
    for i in reversed(range(len(c))):
        c[i] = basis[i][-1]-sum(a*b for a, b in zip(c, basis[i]))
    check(min(c) > 0, "weight sign")
    check(apply(c, rhs) == lhs, "three initial matrices")


def replay(case):
    S = case["scale"]
    p, *v = case["parameters"]
    check(S > p > 0 and len(v) == 11 and case["n"] == 3)
    A = [v[:3], v[3:6], v[6:9]]
    pi = v[9:]+[S-sum(v[9:])]
    # F[k] and U[k] are scaled by S^k, vector representatives by S.
    zero = [[0]*3]*3
    I = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
    R = ([pair+[S-sum(pair)] for pair in case["rays"]]
         if "rays" in case else [[x*S for x in row] for row in I])
    edges = list(zip(R, R[1:]+R[:1]))
    for j, (u, w) in enumerate(edges):
        check(det(u, w, pi) > 0, "start")
        for i, t in enumerate(R):
            if i != j and i != (j+1) % len(R):
                check(det(u, w, t) > 0, "convexity")

    def inside(f):
        for r in R:
            t = apply(r, f)
            check(sum(t) > 0 or t == [0, 0, 0], "mass")
            check(all(det(u, w, t) >= 0 for u, w in edges), "containment")

    N = case["length"]
    offsets = case["support"]
    check(0 <= min(offsets) <= max(offsets))
    if "difference" in case:
        c, l = case["difference"]
        c = Fraction(c)
        check(c > 0 and 1 <= l < N and max(offsets) <= 2*l)
    else:
        c, l = 0, N
        check(max(offsets) < l)

    F = [zero]
    U = [I, zero, combine(A, A, S, 0)]
    for k in range(1, N+4):
        if k >= 3:
            U.append([[p*x*S**(k-2) for x in pi]]*3)
        f = U[k]
        for j in range(2, k-1):
            f = combine(f, [apply(row, F[k-j]) for row in U[j]], 1, -1)
        F.append(f)
        inside(f)

    def step(i):
        return combine(F[i+1], F[i], c.denominator, -S*c.numerator)

    if c:
        for i in range(N-l, N):
            inside(step(i))

    def stack(seq, j):
        return [x for i in (1, 2, 3) for row in seq(i+j) for x in row]

    direct = F.__getitem__
    lhs = stack(step if c else direct, l)
    rhs = [stack(step, j-l-1) if c and j > l else stack(direct, j) for j in offsets]
    relation(lhs, rhs)
    print(Fraction(p, S), len(R), "rays, integer renewals and 3 matrix tests passed")


if __name__ == "__main__":
    for case in json.loads(Path(__file__).with_name("certificates.json").read_text()):
        replay(case)
