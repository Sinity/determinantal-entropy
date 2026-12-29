"""Finite examples of calculations in the paper. Python 3.10+ standard library."""
from collections import Counter
from fractions import Fraction as F
from itertools import product, permutations, accumulate
from random import Random
from math import gcd, hypot, isclose, log, log2, pi
from cmath import exp, isclose as complex_close


def powers():
    for d in range(2, 101):
        p = F(2*d, d+1)
        assert 1 < p < 2 and d*(2/p-1) == 1 and 2/(1+F(1, d)) == p
    for ps in ((F(1), F(3, 2), F(2)), (F(5, 4), F(4, 3)),
               (F(10, 9), F(10, 9), F(5, 3))):
        costs = [2/p-1 for p in ps]
        assert sum(costs) > 1
        phase = F(0)
        for p, cost in zip(ps, costs):
            if cost:
                share = cost / sum(costs)
                assert p < 2/(1+share)
                phase += share
                q = 2/(1+share)
                assert 1-1/q == (1-share)/2 and 2/q-1 == share
        assert phase == 1
    print("critical powers, shares and projected moment exponents passed")


def mixed():
    # Normalise the c_i by p_i^(3/2), before clipping at p=2.
    # This exhibits compensation below 2 and failure of a spurious
    # saving at 2. Rank reduction drops only zero shares at equality.
    shares = (F(3, 5), F(3, 10), F(1, 10), F(0))
    powers = [2/(1+x) for x in shares]
    J = sum(i*x for i, x in enumerate(shares))
    assert powers[-1] == 2 and sum(shares) == 1 and J == F(1, 2)
    for plus in (F(".4"), F(".5")):
        signed = (plus, -F(".2"), F(0), -F(".2"))
        cost = sum(c if p < 2 else max(c, 0) for c, p in zip(signed, powers))
        assert cost == sum(signed[:-1])
        assert sum(signed)**2 < J/F(32, 3)
        assert (cost**2 < J/F(32, 3)) == (plus == F(".4"))
    for d in range(2, 101):
        p = F(2*d, d+1)
        D = F(23, 2) if d == 2 else F(32, 3)
        J = sum(F(i, d) for i in range(d))
        threshold_sq = J*p**3/(D*d**2)
        assert threshold_sq == p**3*(d-1)/(2*D*d*d)
        if d == 2:
            assert threshold_sq == p**3/(4*23)
    print("mixed coefficients, zero shares and common constants passed")


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def motion():
    # Synthetic symmetric matrix data. Compare the trace calculation with
    # differentiation of the moving projected drift, including cross terms.
    assert F(16 * 5 * 8, 1) / F(3, 2) < 430
    assert F(2 * 4 * 8, 1) / F(3, 2) < 43
    k = F(1, 100)
    n = 0
    for v, b, j, z in product(
        [(F(1), F(0)), (F(3, 5), F(4, 5)), (F(12, 13), -F(5, 13))],
        [(F(1, 2), F(0)), (F(1, 2), F(1, 4)), (F(3, 4), F(-1, 3))],
        [(F(1, 3), F(1, 4)), (F(2, 5), F(3, 8))],
        [(F(1, 80), F(0)), (F(1, 60), F(1, 100))],
    ):
        # J is diagonal with entries j, and z z^T <= k J.
        assert sum(x*x/y for x, y in zip(z, j)) <= k
        D = [[((1+j[i] if i == l else 0)+b[i]*b[l]+b[i]*z[l]+z[i]*b[l])/2
              for l in range(2)] for i in range(2)]
        dv = tuple(dot(row, v) for row in D)
        bp = tuple(b[i]-dot(D[i], b)+z[i] for i in range(2))
        vp = tuple(dv[i]-dot(v, dv)*v[i] for i in range(2))
        c = dot(v, b)
        assert c > 0
        delta = 3-2*(D[0][0]+D[1][1])
        direct = delta-2*(dot(vp, b)+dot(v, bp))/c
        w = (-v[1], v[0])
        Jw = sum(x*x*y for x, y in zip(w, j))
        loss = -dot(w, b)**2-Jw-2*dot(w, b)*dot(w, z)-2*dot(v, z)/c
        assert loss == direct
        assert loss <= -dot(w, b)**2/2-(1-2*k)*Jw-2*dot(v, z)/c
        n += 1
    # Discrete log determinant increments with a varying correction.
    traces = [F(i, 7) for i in (0, 14, 3, 6, 9, 21, 12, 5, 1)]
    corr = [F((i*i) % 7, 9) for i in range(len(traces)+1)]
    score = [sum(1-v for v in traces[:i])+y for i, y in enumerate(corr)]
    s = len(traces)
    for H in range(s):
        for U in range(H+1, s+1):
            area = sum(traces[s-U:s-H])
            assert area == U-H+score[s-U]-score[s-H]-corr[s-U]+corr[s-H]
    print(n, "drift identities and all backward determinant differences passed")


def quantiles():
    # Atomic radial laws in units of t times probability. Fractional
    # deletion by a common tie parameter includes a zero-length shell.
    cuts = [F(1), F(5, 2), F(6), F(15), F(97, 2)]
    for atoms in ([(F(1, 64), 128)], [(F(1, 2), 3), (F(1, 16), 70),
                                       (F(1, 32), 55)]):
        prev, rprev, qprev = 0, None, None
        for cut in cuts:
            rem, retained = cut, []
            for radius, count in atoms:
                removed = min(count, rem)
                rem -= removed
                if count > removed:
                    retained.append((radius, count-removed))
            assert rem == 0
            R = max(r for r, mass in retained)
            q = sum(r*r*mass for r, mass in retained)
            assert sum(mass for r, mass in retained) == 128-cut
            assert 0 < q <= 2 and R*R*cut <= 2
            if prev:
                assert R <= rprev and (cut-prev)*R**2 <= qprev-q
            if len(atoms) == 1:
                assert R == F(1, 64) and q == (128-cut)/4096
            prev, rprev, qprev = cut, R, q
    print("retained radii including split atoms and collapsed shells passed")


def marked_columns():
    # u=e_1, p=e_2. N is proportional to (1,1,0,...), S shears the
    # first coordinate. This distinguishes W^T N from W N.
    total = 0
    for d, B, a, x in product(range(2, 9), (F(1, 1000), F(1, 3), F(1)),
                               (F(1), F(9, 8), F(5, 4)), (F(5), F(1000))):
        H = [1, -1]+[0]*(d-2)
        first = [(a*B-x)*v for v in H]
        cols = [first]+[[a*B*v+(i == j) for j, v in enumerate(H)]
                        for i in range(2, d)]
        gamma = (a*B+sum(z[0] for z in cols[1:]))/(-first[0])
        assert gamma > 0 and x > 4*B
        target = [-gamma*first[i]-sum(z[i] for z in cols[1:]) for i in range(d)]
        assert target[0] == a*B and target[0]+target[1] == 0

        def shear(z, k):
            return [z[0]+k*z[1], *z[1:]]

        for k in (1, 2, 3):
            physical = shear(target, k)
            normal = [1, 1-k]+[0]*(d-2)
            wrong = [1-k, 1]+[0]*(d-2)
            assert all(dot(normal, shear(c, k)) == 0 for c in cols)
            if k != 2:
                assert dot(wrong, physical) != 0
            last = [x0+F(v, 32) for x0, v in zip(physical, normal)]
            coeff = dot(normal, last)/dot(normal, normal)
            moved = [x0-coeff*v for x0, v in zip(last, normal)]
            assert moved == physical and shear(moved, -k) == target
            total += 1
    print(total, "marked targets and physical projections passed")


def insertion():
    # One prescribed mark in four slots. The cutoff on it can be zero.
    prob = [F(9, 10), F(9, 100), F(1, 100)]
    for f_mark in (F(0), F(1, 10**30), F(1)):
        f = [F(1), F(1, 2), f_mark]
        norm = dot(f, prob)
        nu = [p*x/norm for p, x in zip(prob, f)]
        totals = [F(0), F(0)]
        for path in product(range(3), repeat=4):
            if path.count(2) != 1:
                continue
            raw, tilted = F(1), F(1)
            for x in path:
                raw *= prob[x]
                tilted *= prob[x] if x == 2 else norm*nu[x]
            assert raw >= tilted
            totals[0] += raw
            totals[1] += tilted
        assert totals[0] == 4*prob[2]*(1-prob[2])**3
        assert totals[1] == 4*prob[2]*(norm*(1-nu[2]))**3 > 0
    print("disjoint mark insertion and product transfer passed")


def gaps():
    # Counts of paths in a lazy nearest-neighbour walk. Exact projected
    # hits model strips narrower than the spacing, with varying normals.
    law = [(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)]
    paths = [Counter({(0, 0): 1})]
    for _ in range(16):
        nxt = Counter()
        for (x, y), mult in paths[-1].items():
            for dx, dy in law:
                nxt[x+dx, y+dy] += mult
        paths.append(nxt)
    normals = [(1, 0), (1, 1), (2, 1)]
    hist = {}
    for u in normals:
        for s, row in enumerate(paths):
            counts = Counter()
            for x, mult in row.items():
                counts[dot(u, x)] += mult
            hist[u, s] = counts
    pairs = 0
    for n in range(8, 17):
        u = normals[n % 3]
        for s in range(8, n):
            v = normals[s % 3]
            later = hist[u, n-s]
            joint = sum(mult*later[-dot(u, x)] for x, mult in paths[s].items()
                        if dot(v, x) == 0)
            assert 0 < joint <= hist[v, s][0] * max(later.values())
            pairs += 1
    print("fresh gaps at varying later normals passed for", pairs, "pairs")


def dependent_triples():
    def cross(a, b):
        i, j, k = a
        x, y, z = b
        return j*z-k*y, k*x-i*z, i*y-j*x

    zero = (0, 0, 0)
    units = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    cube = list(product((-1, 0, 1), repeat=3))
    normals = set()
    count = 0
    for cols in product(cube, repeat=3):
        if dot(cols[0], cross(cols[1], cols[2])):
            continue
        count += 1
        augmented = list(cols)+units
        x = next(a for a in augmented if a != zero)
        y = next(a for a in augmented if cross(x, a) != zero)
        normal = cross(x, y)
        q = tuple(a//gcd(*normal) for a in normal)
        assert gcd(*q) == 1 and 1 <= dot(q, q) <= 9
        assert all(dot(q, a) == 0 for a in cols)
        normals.add(q)
    assert count <= sum(sum(dot(q, x) == 0 for x in cube)**3 for q in normals)
    print("primitive normal witnesses for", count, "dependent triples")


def schedule():
    # Logarithms in bits. Test a wraparound, a nearly full share and
    # unequal shares, including the previous jump of the same coordinate.
    def phi(s):
        return s*s*log2(s)

    def gain(j):
        return 8*j*log2(j)

    count = 0
    for shares in ([.5, .5], [1/3]*3, [.125, .375, .5], [.99, .01]):
        for j in (20, 75, 100, 1000, 10000):
            last = phi(j)-3*log2(j-1)
            phase = 0
            for i, u in enumerate(shares):
                phase += u
                s = j+phase
                prev = phi(s-u)
                stop = phi(s)-3*log2(j)
                if j >= 75:
                    assert stop > last
                assert isclose(last, prev-3*log2(j if i else j-1))
                curve = u*phi(s-1)+(1-u)*phi(s)-prev
                assert 0 < curve <= u*(1-u)*(log2(s)+1.5/log(2))+1e-5
                drift = -(1-u)*phi(s)/2+gain(j)
                variance = u*phi(s-1)+2*gain(j-1)
                assert variance-last-2*drift < -12*log2(j)
                assert last+drift > phi(s)/3
                last = stop
                count += 1
    print(count, "jump intervals, curvature and variance losses passed")


def margins():
    c, a = F(".749"), F(1, 4)
    assert c < F(3, 4) * (1 - 50 * F(1, 10**6))
    assert F(".99") * c + F(".99")**2 * c**2 > 1 + a
    h = F("1.1")
    assert F(".98")*F("1.98") - F(".56")*h**4/4 > F("1.735")
    assert c - F(".98") + F(".56")*h**3/3 > 0
    assert c/(1-c*F(".8")) > F(7, 4)
    assert F(".99")*c > F(".7")
    p, r = F("1.72"), 1+a
    assert p*r/(2*p-r) < F(".985")
    assert F(".985") + F(2, 100000) < F(".99")
    for rho, b, force, exponent, den in [
        (".4", "2.4", ".7", ".98", F(23, 2)),
        (".6", "1.56", "1.72", ".95", F(32, 3)),
    ]:
        rho, b = F(rho), F(b)
        assert rho*b < min(F(exponent), F(force)*(b-1))
        assert den == 1+2/a+1/rho
        assert F(exponent) < 1-F("1e-5")
        # Near-endpoint choices in (47) and (48).
        e = F("1e-6")
        v0 = (1-3*e)/(2*den)
        beta = (1-e)*a/(2+a)
        assert v0*(1/beta+1/rho) < (1-e)**2/2
        assert beta*(1+1/a)/(1-beta/a) < 1
        assert (a/(2+a))*(1+1/a)/(1-1/(2+a)) == 1
    assert p*r/(2*p-r) == F(215, 219)
    assert 200000*F("2.4") < 10**6
    delta = F("1e-5")
    alpha = delta/100
    assert 1+a*2/(1-a)+2*delta < F("1.67")
    assert F("1.58")*(1+a)/2 < 1-3*delta
    assert (1-a)/(1+a)*(1-3*delta) > F(".599") > 2*F(".295")
    assert F("1.58")-F(".599") == F(".981") < 1-3*delta
    assert F(7, 4)*F(".58") > F(".981")
    assert F(".295") - delta > F(".294") > F(".293")+alpha
    assert 2 - (F("1.67")+2*alpha)/2 > F("1.15") > 1
    assert 1 + F(".293")/2 > F("1.1")
    assert 2 - 2*(1 - 2*F(".293")) > F("1.1")
    assert F("1.67")/2 < 1
    assert min(1-(F(".835")+alpha)/2, (F(".5")-alpha)/4) > F(".1")
    for u in (F(1, 2), F(2)):
        assert F(".293") - u/10 >= F(".093")
        assert F(".9")*u - F(".414") >= F(".036")
    assert 2*alpha < delta/2
    assert 2-2*(1-delta+2*alpha) > delta
    assert F(".005")/2 > alpha
    assert F("1.02")*F(".99") > 1
    print("rational checks of slope, protection, deletion and Fourier losses passed")


def compression():
    # Axial height scales like l/M after compression and division by sqrt(l).
    # All unmarked first heights must be capped before taking the last slice.
    count = 0
    for d, root, scale in product(range(2, 10), (2, 5, 100), (10, 10**8)):
        l, M = root**2, root**3*scale
        heights = [F(l*(j+10), 10) for j in range(d)]
        for remainder in (F(-1, 4), F(0), F(1, 4)):
            first = (heights[0]-M)/M
            cols = [[first, -first]+[F(0)]*(d-2)]
            for j in range(1, d-1):
                u = heights[j]/M
                cols.append([u, -u]+[F(int(k == j)) for k in range(1, d-1)])
            last = [heights[-1]/M, -heights[-1]/M]+[remainder-1]*(d-2)
            coef = [None]+[remainder-1]*(d-2)
            coef[0] = (heights[-1]-dot(coef[1:], heights[1:-1]))/(heights[0]-M)
            assert all(b < 0 for b in coef)
            assert l <= -M*coef[0] <= 4*d*l
            assert last == [dot(coef, col) for col in zip(*cols)]
            assert abs(sum(z[0] for z in cols[1:])) <= 2*d*F(l, M)
            count += 1
    print(count, "compressed targets and positive small weights passed")


def transport():
    # L(x,z) is the older transition times the newer one. Reversing
    # order or using the inverse transpose fails on these shears.
    def mv(A, v):
        return tuple(dot(row, v) for row in A)

    def tr(A):
        return list(zip(*A))

    def prod(A, B):
        return [[dot(row, col) for col in tr(B)] for row in A]

    A, B = [[3, 1], [1, 2]], [[4, 0], [0, 1]]
    L = prod(A, B)
    p = (F(3, 5), F(4, 5))
    v = mv(tr(B), mv(tr(A), p))
    assert v == mv(tr(L), p) and v != mv(L, p)
    e = (F(5, 13), F(12, 13))
    le = mv(L, e)
    assert dot(p, le) == dot(v, e) and 4*dot(v, e)**2 > dot(v, v)
    w = (-le[1], le[0])
    for u in [(F(2), F(5)), (F(1), F(-1))]:
        for M in (10, 10**6):
            cut = tuple(x-(1-F(1, M))*dot(u, e)*y for x, y in zip(u, e))
            assert dot(w, mv(L, cut)) == dot(w, mv(L, u))
    print("ordered covector transport and protected projections passed")


def tilted_pulses():
    # Toy unweighted draws Y=(1/t,J), P(J=+1)=P(J=-1)=1/(2t).
    # Opposite oblique tilts have weights k**J (axial factor cancels).
    tested = 0
    for t, k in product((8, 10, 100, 10000, 10**8), (F(2), F(1, 2))):
        values = (-1, 0, 1)
        law = [F(1, 2*t), 1-F(1, t), F(1, 2*t)]
        norm = sum(p * k**j for j, p in zip(values, law))
        lr = [k**j / norm for j in values]
        pi = [p*r for p, r in zip(law, lr)]
        assert sum(pi) == 1 and norm == 1+F(1, 4*t)
        h = t * (pi[2] - pi[0])
        assert abs(h) == F(3*t, 4*t+1)
        assert sum((j-h/t)*p for j, p in zip(values, pi)) == 0
        assert t * sum(p * (j-h/t)**2 for j, p in zip(values, pi)) > 1
        assert t * sum(p * (r-1)**2 for p, r in zip(law, lr)) < 2
        # The opposite tilt misses transverse centring for this mark.
        assert abs(sum((j+h/t)*p for j, p in zip(values, pi))) == 2*abs(h)/t
        tested += 1
    print(tested, "rational mark-dependent likelihood tests passed")


def directional_moments():
    # Asymmetric three-point measures, mixed with axial mass. Exercise
    # a non-diagonal T with N = diag(1,x), including near equality x=1.
    tested = 0
    for a, b, q in product((F(1, 3), F(1, 2), F(3, 4), F(1)),
                           (F(1, 2), F(1), F(4, 3)), (F(0), F(1, 3), F(1))):
        if a*b > 1:
            continue
        mu = [(a, q*b/(a+b)), (-b, q*a/(a+b)), (F(0), 1-q)]
        x = q*a*b
        r = (1+x*x)/(1+x)
        assert r >= F(4, 5)
        # Direction (1,z)/sqrt(1+z^2) with mass p*(1+z^2).
        A, B, C = F(1), F(0), x
        for j in range(10):
            assert A >= r**j
            assert A+C >= (1+x)*r**j
            weights = [(z, p*(A+2*z*B+z*z*C)/(1+z*z)) for z, p in mu]
            u, v, w = (sum(weight*(z**i if i else 1) for z, weight in weights)
                       for i in range(3))
            assert u+w == x*(A+C)+(1-x)*A
            A, B, C = u, v, w
            tested += 1
    print(tested, "directional moment recurrences passed")


def envelope(slopes, delay):
    # Units of F are quarters. Thus the delay envelope declines at rate 1.
    # Record all intersections of active candidate affine pieces, so the
    # grid includes every change of slope, even between integer knots.
    f = [0]
    for v in slopes:
        f.append(f[-1]+v)
    data = []
    neg = F(0)
    for i, v in enumerate(slopes):
        recent = max(f[max(0, i-delay+1):i+1])
        lines = [(F(recent), 0), (F(f[i]), v)]
        if i >= delay:
            old = max(f[k]+k-i+delay for k in range(i-delay+1))
            lines.extend([(F(old), -1), (F(f[i-delay]), slopes[i-delay])])
        knots = {F(0), F(1)}
        for (u, a), (w, b) in product(lines, repeat=2):
            if a != b and 0 < (w-u)/(a-b) < 1:
                knots.add((w-u)/(a-b))
        for h in sorted(knots):
            p = max(u+a*h for u, a in lines)
            if data:
                prev = data[-1]
                if prev[0] == i+h:
                    assert prev[2] == p
                    continue
                assert p >= prev[2]-(i+h-prev[0])
                neg += max(F(0), prev[2]-p)
            data.append((i+h, f[i]+v*h, p, neg))
    return data


def forward_test():
    rng = Random(457939)
    b = F(11, 100)  # physical units
    sigma = 5*b/(1-4*b)
    assert sigma < 1
    pairs = noncontact = 0
    for _ in range(80):
        delay = rng.choice((1, 2, 4))
        path = [rng.choice((-4, -2, -1, 0, 1, 4)) for _ in range(36)]
        ds = envelope(path, delay)
        # The criterion is affine between consecutive recorded knots.
        for i, (s, fs, ps, vs) in enumerate(ds[:-1]):
            if any(v-vs > 4*b*(y-s) for y, _, _, v in ds[i+1:]):
                continue
            assert ps-fs <= 4*delay
            noncontact += int(ps > fs)
            for z, fz, _, _ in ds[i:]:
                if ds[-1][0]-z >= ds[-1][3]+1:
                    assert fs-fz <= 4*delay+4*sigma*(z-s)
                    pairs += 1
    assert noncontact > 0 and pairs > 0
    print(pairs, "forward inequalities,", noncontact, "regular noncontacts passed")


def cap_failure():
    # Squared normalized row lengths on two diagonals, in log base two.
    # Times 4n and 8n, equal shares. Single positive rank-one update.
    for n in range(1, 31):
        x, y = 4*n, 8*n
        old, new = (3*n, n), (3*n, 5*n)
        assert sum(old) == x and sum(new) == y
        assert 2**old[0] == 2**new[0] and 2**old[1] < 2**new[1]
        r = [[z-t//2 for z in col] for t, col in ((x, old), (y, new))]
        simultaneous = max(map(sum, r))
        rolling = sum(map(max, zip(*r)))
        assert simultaneous == 0 and rolling == (y-x)//2 > 0
        assert old[0]+new[1] == (x+y)//2+rolling
    print("30 mixed-time diagonal counterchecks passed")


def running_extrema():
    # Discrete analogue with densities in {0,1,2,6}, threshold 2.
    # Bad length counts cells starting at a failed forward contact,
    # or ending at a failed backward one. Compare all interval averages.
    tested = 0
    for mass in product((0, 1, 2, 6), repeat=7):
        a = list(accumulate(mass, initial=0))
        g = [2*i-y for i, y in enumerate(a)]
        f = [g[i] > min(g[i:]) for i in range(8)]
        b = [g[i] < max(g[:i+1]) for i in range(8)]
        assert 2*max(sum(f), sum(b)) <= sum(mass)
        for i in range(8):
            assert f[i] == any(a[j]-a[i] > 2*(j-i) for j in range(i+1, 8))
            assert b[i] == any(a[i]-a[j] > 2*(i-j) for j in range(i))
            tested += 1
    print(tested, "one-sided contact pairs")


def projected_minors():
    tested = words = 0
    for d in range(2, 6):
        # Repeated root time and d-1 updates. Distinct slots in every minor.
        for beta in [[1]*d, list(range(d, 0, -1)), [27, 1]+[0]*(d-2)]:
            widths = [9, 1, 17, 3][:d-1]
            times = [8]*d + list(accumulate(widths, initial=8))[1:]
            target = sum(beta[i]*times[-1-i] for i in range(d))
            maximum = -1
            for slots in permutations(range(2*d-1), d):
                maximum = max(maximum, sum(beta[i]*times[j] for i,j in enumerate(slots)))
                tested += 1
            assert maximum == target
            weight = sum(i*x for i,x in enumerate(beta))
            assert weight == sum(min(x,y) for i,x in enumerate(beta) for y in beta[i+1:])
            # On cyclic strings the weighted ages add without boundary errors.
            for h in product((1, 3, 8), repeat=6):
                total = sum(x*sum(h[(j-k)%6] for k in range(i))
                            for j in range(6) for i,x in enumerate(beta))
                assert total == weight*sum(h)
                words += 1
    print(tested, "minor assignments and", words, "cyclic duration sums")


def planar():
    # Differentiate the signed distance in the compressed coordinates.
    # Check the joint time factor when the first walk has one slot fixed.
    for u, v, w, z in [(1., -.7, .8, .2), (-.95, .4, .05, -.02),
                       (-1., .7, 0., .1), (-6., -.3, 1., .1)]:
        def geom(x):
            A, B = x[:2], x[2:]
            radius = hypot(*A)
            N = (-A[1]/radius, A[0]/radius)
            k = -dot(A, B)/radius**2
            return dot(N, B), (k*N[0], k*N[1], N[0], N[1])

        x = [u, v, w, z]
        _, grad = geom(x)
        dx = 1e-5
        for i in range(4):
            a, b = x.copy(), x.copy()
            a[i] -= dx
            b[i] += dx
            diff = (geom(b)[0]-geom(a)[0])/(2*dx)
            assert isclose(diff, grad[i], abs_tol=1e-9)
    for z in (0, .13, 1.8, pi, 2*pi-.003):
        phi = lambda u: (exp(2j*u)+2*exp(-1j*u))/3
        f, g = phi(z), phi(.3*z)
        weights = {n: (n-2)**3*(12-n)**3 for n in range(3, 12)}
        value = sum(w*f**(n-1)*g**n for n, w in weights.items())
        for p in range(1, 6):
            weights = {n: weights.get(n, 0)-weights.get(n-1, 0)
                       for n in range(3, 12+p)}
            rhs = sum(w*g*(f*g)**(n-1) for n, w in weights.items())
            assert complex_close((1-f*g)**p*value, rhs, abs_tol=1e-9)
    for offset in range(11):
        old = F(1)
        for j in range(1, 14):
            new = old*F(20-offset, 20)
            def kernel(i):
                Z = 2**i
                return F(Z, 1+(offset*Z)**2)
            loss = (old-new)*kernel(j-1)
            assert loss >= 0
            assert new*kernel(j)-old*kernel(j-1) == new*(kernel(j)-kernel(j-1))-loss
            old = new
    print("signed gradient, inserted slot, time differences and mask losses passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    powers()
    mixed()
    schedule()
    margins()
    directional_moments()
    tilted_pulses()
    motion()
    quantiles()
    marked_columns()
    insertion()
    compression()
    transport()
    forward_test()
    running_extrema()
    cap_failure()
    projected_minors()
    planar()
    gaps()
    dependent_triples()
