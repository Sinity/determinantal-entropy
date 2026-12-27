"""Numerical checks for pair-information.tex (floating point, not part of the proof)."""
import numpy as np, itertools, math
rng=np.random.default_rng(3)
def law(K):
    n=len(K); out=[(1.,K.astype(complex))]; ps=[]
    def go(w,M):
        if len(M)==0: ps.append(w); return
        x=min(max(M[0,0].real,0.),1.)
        for bit,q in ((1,x),(0,1-x)):
            if q<1e-13: continue
            go(w*q,M[1:,1:]-np.outer(M[1:,0],M[0,1:])*(1/x if bit else -1/(1-x)))
    go(1.,out[0][1]); return ps
h=lambda x: 0. if x<=1e-15 or x>=1-1e-15 else -x*math.log(x)-(1-x)*math.log(1-x)
def pair(x,y,d):
    H=0
    for u in (x*y-d,x*(1-y)+d,(1-x)*y+d,(1-x)*(1-y)-d):
        if u>1e-15: H-=u*math.log(u)
    return h(x)+h(y)-H
def check(K):
    n=len(K); x=np.real(np.diag(K)); D=sum(map(h,x))+sum(p*math.log(p) for p in law(K) if p>0)
    I=sum(pair(x[i],x[j],abs(K[i,j])**2) for i,j in itertools.combinations(range(n),2))
    s=float(np.sum(x*(1-x))); return I,D,s
lo=9;up=0
for trial in range(400):
    n=int(rng.integers(2,10)); A=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)); U,_=np.linalg.qr(A)
    kind=trial%4
    if kind==0: l=(rng.random(n)<rng.random()).astype(float)
    elif kind==1: l=rng.random(n)
    elif kind==2: l=rng.random(n)**8
    else:
        l=(rng.random(n)<.5).astype(float); E=np.eye(n)+.1*A; U,_=np.linalg.qr(E)
    I,D,s=check((U*l)@U.conj().T)
    if I<1e-9: continue
    lo=min(lo,D/I); up=max(up,D/(I*(1+max(0,math.log(s/I)))))
print("400 random kernels: min D/I2 =",round(lo,6)," max D/(I2(1+log+(s/I2))) =",round(up,4)); assert lo>=1-1e-9
# the sharpness example of Section 9, one coordinate per direction: count is n, D >= -log P(product count = n)
for n in (16,256,4096,65536):
    u=n**-.5; x=np.r_[np.full(n,u),np.full(n,1-u)]; s=2*n*u*(1-u); d=u*(1-u)/n
    # upper-lower pairs only; the upper block is u*I here
    I=n*n*pair(u,1-u,d)
    lam=np.linspace(-math.pi,math.pi,200001); ph=(1-u+u*np.exp(1j*lam))**n*(u+(1-u)*np.exp(1j*lam))**n*np.exp(-1j*n*lam)
    m=float(np.mean(ph[:-1].real)); print(n,"I2 = %.4f, s = %.1f, D >= %.4f, half log s = %.4f"%(I,s,-math.log(m),.5*math.log(s)))
