"""Bound a polynomial in t=1/2-b and z=p-P, exactly over Q[a]/(M)."""
from fractions import Fraction as Q
from attain import R, need


def interpolate(values):
    # Newton forward differences, at consecutive integer arguments starting at 0.
    ans = [R(0)]*len(values)
    basis = [Q(1)]
    while values:
        for i, u in enumerate(basis):
            ans[i] += u*values[0]
        k = len(basis)-1
        basis = [(x-k*y)/(k+1) for x, y in zip([0]+basis, basis+[0])]
        values = [y-x for x, y in zip(values, values[1:])]
    return ans


a = R([0, 1])
P = (a*a-a*Q(1, 2)+Q(3, 4))*Q(1, 2)


def target(t, z):
    b = Q(1, 2)-t
    p = P+z
    L = (5*b**4-4*b**3-6*b*b*p+3*b*b-2*b*p*p+8*b*p-2*b+6*p*p-6*p+1)
    def g(x):
        return (2-2*b-p)*x-x*x
    return (2*b+p-1)*(L+2*p*g(a))+2*b**3*(g(b)-g(a))


def check():
    cols = [interpolate([target(t, z) for t in range(6)]) for z in range(4)]
    T, Z = Q(1, 25), Q(3, 200)
    u, v = R(0), R(0)
    for i, row in enumerate(zip(*cols)):
        for j, r in enumerate(interpolate(row)):
            if (i, j) == (0, 0):
                need(r.zero())
            elif (i, j) == (1, 0):
                u += r
            elif (i, j) == (0, 1):
                v += r
            elif r.positive():
                if i:
                    u += r*T**(i-1)*Z**j
                else:
                    v += r*Z**(j-1)
            else:
                need(r.zero() or (-r).positive())
    need((-u-Q(3, 1000)).positive() and (-v-Q(1, 20)).positive())
    print("constant zero, upper bound -3t/1000 - z/20")


if __name__ == "__main__":
    check()
