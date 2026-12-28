"""Rank-four all-length cone test. Only Python's standard library required."""
import json
from fractions import Fraction as Q
from pathlib import Path
from independent import apply, check, combine, det, relation
from verify import denominator, recurrence


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def frame(rows):
    # Row combination coefficients are obtained by dotting with signed minors.
    cols = []
    for i in range(4):
        t = rows[:i]+rows[i+1:]
        cols.append([(-1)**(i+j)*det(*(r[:j]+r[j+1:] for r in t)) for j in range(4)])
    d = dot(rows[0], cols[0])
    check(d and all(dot(r, c) == d*(i == j) for i, r in enumerate(rows)
                    for j, c in enumerate(cols)), "inverse")
    return cols if d > 0 else [[-x for x in c] for c in cols]


def containment(R, faces):
    # The apex e is an additional generator. No need to trust a triangulation.
    frames = []
    neighbors = {}
    seen = {}
    for h, f in enumerate(faces):
        frames.append(frame([R[-1]]+[R[i] for i in f]))
        for i in range(3):
            edge = tuple(sorted(f[:i]+f[i+1:]))
            if edge in seen:
                k, j = seen[edge]
                neighbors[h, i] = k
                neighbors[k, j] = h
            seen[edge] = (h, i)

    def visit(t, hint):
        # Walk over neighboring triples for speed only. Fall back to a scan.
        tried = set()
        while hint is not None and hint not in tried:
            tried.add(hint)
            u, *cols = frames[hint]
            bad = next((i for i, c in enumerate(cols) if dot(t, c) < 0), None)
            if bad is None:
                if dot(t, u) >= 0:
                    return hint
                break
            hint = neighbors.get((hint, bad))
        return next(i for i, cols in enumerate(frames) if all(dot(t, c) >= 0 for c in cols))
    return visit


def test(data):
    S = data["scale"]
    p, *z = data["parameters"]
    a, w = z[:4], z[4:]+[S-sum(z[4:])]
    check(S > p > 0 and min(w) > 0 and len(w) == 4 and len(set(a)) == 4, "rank")
    R = data["rays"]+[[data["grid"]]*4]
    check(data["grid"] > 0 and all(len(r) == 4 and dot(w, r) > 0 for r in R), "rays")
    visit = containment(R, data["faces"])
    A = [[S*x*int(i == j) for j in range(4)] for i, x in enumerate(a)]
    J = [[p*x for x in w]]*4
    offsets = [2, 25, 26, 27, 30, 32, 33, 44, 45]
    D = denominator(Q(p, S), [[Q(x, S*S) for x in row] for row in A],
                    [Q(x, S) for x in w])
    recurrence(D, 70, offsets, (Q(1, 4), 24))
    # Integer S^k F_k by direct left renewal.
    zero = [[0]*4]*4
    U, F = [None, zero, A], [zero, zero, A]
    for k in range(3, 71):
        U.append(combine(J, J, S**(k-2), 0))
        f = U[k]
        for j in range(2, k-1):
            f = combine(f, [apply(row, F[k-j]) for row in U[j]], 1, -1)
        F.append(f)

    def step(k):
        return combine(F[k+1], F[k], 4, -S)

    def stack(seq, j):
        return [v for i in (1, 2, 3) for row in seq(i+j) for v in row]

    # Second proof of the recurrence, by a common relation in three matrices.
    relation(stack(step, 24), [stack(F.__getitem__, j) if j <= 24 else stack(step, j-25)
                               for j in offsets])
    count = 0
    for g in F[2:]+[step(k) for k in range(46, 70)]:
        hint = 0
        for r in R:
            hint = visit([dot(row, r) for row in g], hint)
            count += 1
    print("density", Q(p, S), "rank 4, generators", len(R),
          "containments", count, "shift 24, multiplier 1/4")


if __name__ == "__main__":
    test(json.loads(Path(__file__).with_name("four.json").read_text()))
