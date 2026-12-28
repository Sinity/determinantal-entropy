"""An independent integer Hankel and supporting-plane replay for four.json."""
from fractions import Fraction
import json
from pathlib import Path


def insist(ok):
    if not ok:
        raise ValueError("failed Hankel audit")


def minors(rows):
    if len(rows) == 1:
        a, b = rows[0]
        return [b, -a]
    return [(-1)**j*det([r[:j]+r[j+1:] for r in rows]) for j in range(len(rows)+1)]


def det(rows):
    if len(rows) == 1:
        return rows[0][0]
    return sum(x*y for x, y in zip(rows[0], minors(rows[1:])))


def fit(samples):
    # Minimal monic recurrence of these scaled moments, when the final
    # Hankel block has the known full number of modes.
    for n in range(1, len(samples)//2+1):
        H = [samples[i:i+n] for i in range(n)]
        d = det(H)
        insist(d != 0)
        c = [Fraction(det(H[:j]+[samples[n:2*n]]+H[j+1:]), d) for j in range(n)]
        misses = [k for k in range(n, len(samples))
                  if samples[k] != sum(x*y for x, y in zip(c, samples[k-n:k]))]
        if misses:
            print("order", n, "first miss", misses[0])
        else:
            insist(all(x.denominator == 1 for x in c))
            return [int(x) for x in c]
    raise ValueError("samples")


def faces(points, triangles, center):
    # Maximal face count proves completeness of the support tests.
    keys = {tuple(sorted(t)) for t in triangles}
    insist(len(keys) == 2*len(points)-4 and len(points) > 3)
    normals = []
    for t in keys:
        insist(len(set(t)) == len(t) == 3 and 0 <= t[0] <= t[2] < len(points))
        h = minors([points[i] for i in t])
        if sum(x*y for x, y in zip(h, center)) < 0:
            h = [-x for x in h]
        insist(sum(x*y for x, y in zip(h, center)) > 0)
        for i, v in enumerate(points):
            d = sum(x*y for x, y in zip(h, v))
            insist(d == 0 if i in t else d > 0)
        normals.append(h)
    return normals


def inside(v, planes):
    # Keep the leading 512 bits, bounding discarded low bits outwards.
    insist(v[0] > 0)
    k = max(0, max(abs(x).bit_length() for x in v)-512)
    x, y, z, t = [a >> k for a in v]
    for a, b, c, d in planes:
        insist(a*x+b*y+c*z+d*t > abs(a)+abs(b)+abs(c)+abs(d))


def relation(G, S):
    # Unknown positive coefficients on G_2 and eight shifted differences.
    def column(seq, j):
        return [x for i in range(1, 4) for x in seq[i+j]]
    D = [None]+[[4*x-S*y for x, y in zip(G[i+1], G[i])] for i in range(1, 70)]
    columns = [column(G, 2)]+[column(D, i) for i in [0, 1, 2, 5, 7, 8, 19, 20]]
    rows = [list(map(Fraction, r)) for r in zip(*columns, column(D, 24))]
    for j in range(9):
        k = next(i for i in range(j, len(rows)) if rows[i][j])
        rows[k], rows[j] = rows[j], rows[k]
        rows[j] = [x/rows[j][j] for x in rows[j]]
        for k in range(len(rows)):
            if k != j:
                rows[k] = [x-rows[k][j]*y for x, y in zip(rows[k], rows[j])]
    insist(all(row[-1] > 0 for row in rows[:9]))
    insist(all(not any(row) for row in rows[9:]))
    return D


def audit(data):
    S = data["scale"]
    p, *params = data["parameters"]
    roots = params[:4]
    w = params[4:]+[S-sum(params[4:])]
    insist(len(w) == 4 and 0 < p < S and min(w) > 0)
    samples = [sum(b*a**i for a, b in zip(roots, w)) for i in range(8)]
    c = fit(samples)
    insist(len(c) == 4)
    for a in roots:
        insist(a**4 == sum(x*a**i for i, x in enumerate(c)))
    center = samples[:4]

    def transform(v):
        return [sum(b*a**i*x for a, b, x in zip(roots, w, v)) for i in range(4)]

    def shift(v):
        return v[1:]+[sum(x*y for x, y in zip(c, v))]

    def returns(v):
        # Apply the left-hand order-three matrix recurrence to one vector.
        Z = [0]*4
        G = [Z, Z, [x*S for x in shift(v)], [x*p*S*v[0] for x in center]]
        for i in range(4, 71):
            u, t, r = G[-3:]
            f = shift([S*x-y for x, y in zip(u, t)])
            G.append([S*(x+y-p*u[0]*b) for x, y, b in zip(r, f, center)])
        return G

    # Check the combination first on four basis vectors simultaneously.
    tests = [returns([int(i == j) for j in range(4)]) for i in range(4)]
    relation([sum(rows, []) for rows in zip(*tests)], S)
    V = [transform(v) for v in data["rays"]]
    insist(all(v[0] > 0 for v in V))
    H = faces(V, data["faces"], center)
    for v in V:
        G = returns(v)
        for g in G[2:]:
            inside(g, H)
        for k in range(46, 70):
            inside([4*x-S*y for x, y in zip(G[k+1], G[k])], H)
    print("order 4, density", Fraction(p, S), "planes", len(H), "checked")


if __name__ == "__main__":
    data = json.loads(Path(__file__).with_name("four.json").read_text())
    audit(data)
