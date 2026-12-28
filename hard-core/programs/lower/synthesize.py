"""Optional discovery replay for the rank-four construction. No disk writes."""
import argparse
import json
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.spatial import ConvexHull
import four


def model(y):
    return y[0], np.diag(y[1:5]), np.r_[y[5:], 1-y[5:].sum()]


def initial(y, n, scale):
    p, A, w = model(y)
    J = p*np.outer(np.ones(4), w)
    f = [-np.eye(4), 0*J, A, J]
    for _ in range(4, n+1):
        f.append(f[-1]-(f[-2]-f[-3])@A-f[-3]@J)
    return np.array(f)/scale**np.arange(n+1)[:, None, None]


def contacts(y, depth=42):
    """Adaptively select opposing word pairs. Differentiate the selected tests."""
    # The imaginary parts carry the derivatives for eight parameter directions.
    pert = y+np.eye(8)*1.e-20j
    F = np.stack([initial(z, 14, .445)[2:] for z in pert])
    w = np.array([model(z)[2] for z in pert])
    X = np.ones((8, 1, 4), dtype=complex)
    rows = []
    for k in range(depth):
        Z = (X[:, None, :, :]@F.transpose(0, 1, 3, 2)).reshape(8, -1, 4)
        mass = (Z*w[:, None, :]).sum(2)
        if mass.real.min() < .01:
            raise ValueError("poor pivot or failed word")
        Z /= mass[:, :, None]
        I = ConvexHull(Z[0, :, :-1].real).vertices
        X = Z[:, I]
        if k not in [2, 3, 4, 5, 7, 9, 12, 16, 21, 28, 35, depth-1]:
            continue
        val = (X[0].real*w[0].real)@X[0].real.T
        r = np.arange(len(I))
        c = val.argmin(1)
        good = val[r, c] < .15
        C = np.sum(X[:, r[good]]*X[:, c[good]]*w[:, None, :], axis=2)
        rows.append(C)
        if val.min() < -.01:
            break
    T = np.concatenate(rows, axis=1)
    return T[0].real, T.imag.T/1.e-20


def optimize(y, steps):
    scale = 1.
    widths = np.array([.000002, .0003, .000025, .000035, .000015,
                       .000035, .000025, .000035])
    for _ in range(steps):
        f, g = contacts(y)
        fit = linprog(-np.eye(8)[0], -g*widths, f-.00002, bounds=(-scale, scale),
                      options={"primal_feasibility_tolerance": 1.e-10})
        if not fit.success:
            break
        for a in range(8):
            z = y+widths*fit.x*2**(-a)
            try:
                if contacts(z)[0].min() >= min(0, .95*f.min()):
                    break
            except ValueError:
                continue
        else:
            break
        if fit.x[0] < 0 or a >= 2:
            scale *= .75
        if a == 0:
            scale = min(scale*1.35, 5.)
        y = z
    return y


def generators(y):
    # The naive matrix recurrence has spurious unit roots. Use the scalar
    # recurrence past index nine to avoid amplifying cancellation errors.
    p, A, w = model(y)
    I = np.eye(4)
    O = 0*I
    M = np.block([[O, I, O], [O, O, I], [A-p*np.outer(np.ones(4), w), -A, I]])
    roots = sorted([z for z in np.linalg.eigvals(M) if abs(z-1) > 1.e-4],
                   key=abs, reverse=True)
    if len(roots) != 9:
        raise ValueError("scalar degree")
    q = np.poly(roots)
    F = list(initial(y, 9, 1.))
    for k in range(10, 71):
        F.append(-sum(q[j]*F[k-j] for j in range(1, 10)))
    F = np.array(F)
    return np.concatenate([F[2:71], F[47:71]-.25*F[46:70]]), w


def expose(G, w, eps):
    U = np.ones((1, 4))
    for step in range(100):
        V = (U@G.transpose(0, 2, 1)).reshape(-1, 4)
        mass = V@w
        if mass.min() <= 0:
            raise ValueError("nonpositive image")
        V = V/mass[:, None]
        if step:
            E = ConvexHull(U[:, :-1]).equations
            V = V[ConvexHull(V[:, :-1]).vertices]
            err = (V[:, :-1]@E[:, :-1].T+E[:, -1]).max(axis=1)
            if err.max() < -1.e-12:
                return U
            V = V[err >= -1.e-12]
        V = 1+(1+eps)*(V-1)
        W = np.vstack((U, V))
        U = W[ConvexHull(W[:, :-1]).vertices]
        if len(U) > 1200:
            break
    raise ValueError("cone search did not close")


def prune(U, G, w):
    V = U@G.transpose(0, 2, 1)
    V = V/(V@w)[:, :, None]
    U = U[:, :-1]
    todo = list(range(len(U)))
    np.random.default_rng(42).shuffle(todo)
    keep = set(todo)
    while todo:
        j = todo.pop()
        rest = sorted(keep-{j})
        E = ConvexHull(U[rest]).equations
        E = E[E[:, :-1]@U[j]+E[:, -1] > -3.e-12]
        if (len(E) and np.max(V[:, rest, :-1]@E[:, :-1].T+E[:, -1]) < -3.e-12
                and np.max(E[:, :-1].sum(1)+E[:, -1]) < -3.e-12):
            keep.remove(j)
    X = U[sorted(keep)]
    return np.c_[X, (1-X@w[:-1])/w[-1]]


def synthesize(y, eps):
    G, w = generators(y)
    U = prune(expose(G, w, eps), G, w)
    return dict(scale=10**12, parameters=[round(float(t)*10**12) for t in y],
                grid=10**14, rays=np.rint(U*10**14).astype(np.int64).tolist(),
                faces=ConvexHull(U[:, :-1]).simplices.tolist())


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--steps", type=int, default=0)
    parser.add_argument("--inflate", type=float, default=1.e-7)
    parser.add_argument("--previous", action="store_true", help="use pre-contact parameters")
    parser.add_argument("--show", action="store_true")
    args = parser.parse_args()
    src = json.loads(Path(__file__).with_name("four.json").read_text())
    y = np.array(src["parameters"])/src["scale"]
    if args.previous:
        y = np.array([361275061610, 66450035943, 10487314546, 138954767631,
                      493515647881, 5261796126, 11760065846, 27854798126])/10**12
    proposed = np.round(optimize(y, args.steps), 12)
    data = synthesize(proposed, args.inflate)
    four.test(data)
    if args.show:
        print(json.dumps(data))
