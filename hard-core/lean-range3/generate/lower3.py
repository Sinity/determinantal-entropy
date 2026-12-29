"""Write Density30/Data3.lean, the integers for the lower bound at range three.
The matrices are those of Section 8. The kernel checks all relations between the numbers.
Usage: python3 -I -B lower3.py > Data3.lean"""
import sys
from fractions import Fraction as Q
S = 10**11
P = 3817                                  # p = 3817 / 10^4
W = (8266906, 1733094)                    # w = W / 10^7
A = ((4994249, 766383), (2804596, 77068))
C = ((2630881, 798341), (3962968, 427152))
NODES = [32, 15, 15, 10, 10, 10]          # hundredths
DEPTH = 51                                # f(0), ..., f(50)


def mul(a, b):
    return [[sum(x*y for x, y in zip(r, c)) for c in zip(*b)] for r in a]


J = [[P*w for w in W]]*2
T = [[int((i, j) in ((0, 0), (3, 1), (4, 2), (5, 3), (6, 4))) for j in range(7)] for i in range(7)]
R = [[P] + [-J[i][j] for j in (0, 1)] + [A[i][j]*10**4 - J[i][j] for j in (0, 1)]
     + [C[i][j]*10**4 - J[i][j] for j in (0, 1)] for i in (0, 1)]
U = [list(W), [1, 0], [0, 1]] + [[0, 0]]*4
UR = mul(U, R)
X = [[S*T[i][j] - UR[i][j] for j in range(7)] for i in range(7)]
assert mul(R, U) == [[0, 0], [0, 0]]
# Characteristic polynomial by Faddeev and LeVerrier: X^7 = sum q_k X^k.
M, q = [[int(i == j) for j in range(7)] for i in range(7)], [0]*7
for k in range(1, 8):
    XM = mul(X, M)
    t = sum(XM[i][i] for i in range(7))
    assert t % k == 0
    q[7-k] = t//k
    M = [[XM[i][j] - (t//k)*(i == j) for j in range(7)] for i in range(7)]
assert not any(map(any, M))
orbit = [U]
for k in range(7):
    orbit.append(mul(X, orbit[-1]))
assert orbit[7] == [[sum(q[k]*orbit[k][i][j] for k in range(7)) for j in (0, 1)] for i in range(7)]
seq = {}
for i in (0, 1):
    for j in (0, 1):
        f = [mul(R, orbit[k])[i][j] for k in range(7)]
        while len(f) < DEPTH:
            f.append(sum(a*b for a, b in zip(q, f[-7:])))
        seq[i, j] = f
        assert f[0] == 0 and min(f[1:]) > 0
c = [S*x//100 for x in NODES]
# Newton basis b_0 = 1, b_(i+1) = (x - c_i) b_i. N is multiplication by x modulo x^7 - sum q_k x^k.
b = [[1] + [0]*7]
for t in c + [0]:
    b.append([u - t*v for u, v in zip([0] + b[-1][:-1], b[-1])])
rest = [u - v for u, v in zip([0] + b[6][:-1], [-x for x in q] + [1])]
last = [0]*7
for i in reversed(range(7)):
    last[i] = rest[i]
    rest = [u - last[i]*v for u, v in zip(rest, b[i])]
assert not any(rest)
N = [[c[i]*(i == j) + (j == i+1) for j in range(7)] for i in range(6)] + [last]
N2 = mul(N, N); N4 = mul(N2, N2); N8 = mul(N4, N4)
assert min(map(min, N8)) > 0


def newton(v):
    out = [v[0]]
    for t in c:
        v = [y - t*x for x, y in zip(v, v[1:])]
        out.append(v[0])
    return out


for f in seq.values():
    for n in range(37, 45):
        y = newton(f[n:n+7])
        assert min(y) > 0
        if n < 44:
            assert [sum(a*b for a, b in zip(r, y)) for r in N] == newton(f[n+1:n+8])


def mat(m):
    return '!![' + '; '.join(', '.join(map(str, r)) for r in m) + ']'


def vec(v):
    return '![' + ', '.join(map(str, v)) + ']'


print('''import Mathlib.LinearAlgebra.Matrix.Notation

/-! # Integers for the lower bound at range three

Written by `generate/lower3.py`. The matrices of Section 8 are scaled. With `S = 10 ^ 11` the
matrix `X` is `S` times the shift by one empty site, `R` is `S` times the reading of a mark, and
`U` writes a mark. The state is a number and three pairs. -/

namespace Density30.Lower3

/-- The scale. -/
def S : ℤ := 10 ^ 11
''')
print('/-- The shift by one free site. -/\ndef T : Matrix (Fin 7) (Fin 7) ℤ := ' + mat(T))
print('\n/-- Reading a mark, scaled. -/\ndef R : Matrix (Fin 2) (Fin 7) ℤ := ' + mat(R))
print('\n/-- Writing a mark. -/\ndef U : Matrix (Fin 7) (Fin 2) ℤ := ' + mat(U))
print('\n/-- The shift by one empty site, scaled. -/\ndef X : Matrix (Fin 7) (Fin 7) ℤ := ' + mat(X))
print('\n/-- `X ^ 7 = ∑ q k * X ^ k` on the columns of `U`. -/\ndef q : List ℤ := [' + ', '.join(map(str, q)) + ']')
for k in range(1, 8):
    print(f'\ndef orbit{k} : Matrix (Fin 7) (Fin 2) ℤ := ' + mat(orbit[k]))
print('\n/-- The nodes of the Newton basis, scaled. -/\ndef nodes : List ℤ := [' + ', '.join(map(str, c)) + ']')
print('\n/-- The shift in the Newton basis and its powers. -/\ndef N : Matrix (Fin 7) (Fin 7) ℤ := ' + mat(N))
for k, m in ((2, N2), (4, N4), (8, N8)):
    print(f'\ndef N{k} : Matrix (Fin 7) (Fin 7) ℤ := ' + mat(m))
for (i, j), f in seq.items():
    print(f'\n/-- The first {DEPTH} return numbers of the entry ({i}, {j}). -/\ndef table{i}{j} : List ℤ := [\n  ' + ',\n  '.join(map(str, f)) + ']')
print('\nend Density30.Lower3')
print('q', q, 'c', c, file=sys.stderr)
