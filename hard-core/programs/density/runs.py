"""Exact rational checks for the two-state transfer. Run python3 -B runs.py."""
from fractions import Fraction as Q
from itertools import product
from math import prod
from sys import version

def cubic(p):
    return ((80*p-56)*p+7)*p+1

# x = 1/2 - r, H=(2r+p-1) times the gap-eleven quotient at minimal w.
def monomial(x,p):
    return (cubic(p)/16 + x*(-Q(5,4)+Q(15,2)*p-12*p*p+2*p**3)
            +x*x*(-Q(1,2)+Q(11,2)*p-10*p*p) + x**3*(10*p-2)
            +x**4*(1+3*p)-4*x**5)

def h11(r,p,w):
    return (1-2*r+3*r*r-4*r**3+5*r**4-p*(6-12*r+12*r*r)
            +p*p*(6-4*r)-w*(4-6*r-2*p))

def coeffs(D,N,n):
    f=[]
    for i in range(n+1):
        f.append((N[i] if i<len(N) else 0)-sum(f[i-j]*D[j] for j in range(1,min(6,i+1))))
    return f

def algebra():
    # Interpolate polys in r,p,w. The numerator has pc = p - w/r.
    # After multiplying by r, degree <= 12 separately at all indices <=11.
    # Use v=pc independent instead, so no division is necessary.
    for i,j,k in product(range(13),repeat=3):
        r,p,v=map(Q,(i,j,k))
        w=r*(p-v)
        f=coeffs([1,-1,r,p-r,0,w],[0,0,r,v-r,0,w],11)
        assert f[5]==v*(1-2*r)
        assert f[6]==r**3+v*(1-2*r-p)
        assert f[7]==v*(1-2*r-2*p+3*r*r)
        assert f[11]==v*h11(r,p,w)
        if k==0:
            b=2*r+p-1
            assert b*h11(r,p,r*p)+(4-6*r-2*p)*r**4==monomial(Q(1,2)-r,p)
    lo,hi=Q(35775,100000),Q(35776,100000)
    assert cubic(lo)>0>cubic(hi)
    assert -Q(5,4)+Q(15,2)*lo-12*lo**2+2*lo**3 < -Q(11,1000)
    assert -Q(1,2)+Q(11,2)*lo-10*lo**2 < Q(19,100)
    x=Q(1,25)
    assert -Q(11,1000)+Q(19,100)*x+Q(7,4)*x*x+Q(17,8)*x**3 < 0
    print("Gap identities and upper envelope exact.")
    return lo,hi

# Closed intervals with endpoints in 10^-240 Z, rounded outwards at every product.
S=10**240
class I:
    def __init__(self,l,h=None):
        self.l=l
        self.h=l if h is None else h
        assert type(self.l) is int and type(self.h) is int and self.l<=self.h
    def __neg__(self):
        return I(-self.h,-self.l)
    def __add__(self,b):
        return I(self.l+b.l,self.h+b.h)
    def __sub__(self,b):
        return self+(-b)
    def __mul__(self,b):
        v=(self.l*b.l,self.l*b.h,self.h*b.l,self.h*b.h)
        return I(min(v)//S,-((-max(v))//S))

def fixed(q):
    y=q*S
    assert y==int(y)
    return I(int(y))

def root(lo,hi):
    a,b=int(S*lo),int(S*hi)
    def sign(n):
        return ((80*n-56*S)*n+7*S*S)*n+S**3
    while b-a>1:
        m=(a+b)//2
        if sign(m)>0:
            a=m
        else:
            b=m
    assert sign(a)>0>sign(b)
    print("p x 10^15 floor", a//10**225)
    assert a//10**225==b//10**225
    return I(a,b)

def tail(p):
    half=I(S//2)
    one=I(S)
    zero=I(0)
    v=I(S*S//(8*p.h),-((-S*S)//(8*p.l)))
    w=half*(p-v)
    assert 0<v.l<v.h<p.l
    # y_n=y_(n-1)-r y_(n-2)+(r-p)y_(n-3)-w y_(n-5)
    def extend(y,n,forcing=None):
        while len(y)<n:
            t=y[-1]-half*y[-2]+(half-p)*y[-3]-w*y[-5]
            if forcing is not None and len(y)==5:
                t=t+forcing
            y.append(t)
        return y
    def series(N):
        y=[zero]*5
        for i in range(5):
            y[i]=N[i]+y[i-1]-half*y[i-2]+(half-p)*y[i-3]
        return extend(y,k+5,N[5])
    k=256
    a=Q(503,1000)
    width=Q(1,100)
    bounds=[(fixed(a**j*(1-width)),fixed(a**j*(1+width))) for j in range(1,5)]
    def inside(y):
        return y[0].l>0 and all((v-y[0]*l).l>0 and (y[0]*h-v).l>0 for v,(l,h) in zip(y[1:],bounds,strict=True))
    for label,N,Z in [('H',[one]+[zero]*5,set()),('F11',[zero,zero,half,v-half,zero,w],{0,1,5,6,11})]:
        y=series(N)
        assert all(t.l>0 if i not in Z else t.l<=0<=t.h for i,t in enumerate(y))
        assert inside(y[k:])
        print(label,"positive to",k+4,"except",sorted(Z),"entered cone")
    for ray in product(*bounds):
        y=extend([one,*ray],k+5)
        assert all(t.l>0 for t in y)
        assert inside(y[k:])
    print("All 16 rays positive on block, returned strictly inside at",k)

if __name__=="__main__":
    if not __debug__: raise RuntimeError("Enable assertions")
    print(version)
    tail(root(*algebra()))
