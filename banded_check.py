"""Numerical checks for banded-history.tex (floating point, not part of the proof)."""
import numpy as np, itertools, math
rng=np.random.default_rng(5)
def banded(n,b,soft):
    A=np.zeros((n,n),complex)
    for i in range(n):
        for j in range(i,min(n,i+b+1)):
            A[i,j]=rng.normal()+(1j*rng.normal() if j>i else 0); A[j,i]=np.conj(A[i,j])
    l=np.linalg.eigvalsh(A); return (A-(l[0]-soft)*np.eye(n))/(l[-1]-l[0]+2*soft)
worst=math.inf;id_err=0
for trial in range(300):
    b=int(rng.integers(1,4)); m=2*b; n=1+m+2*b; K=banded(n,b,10.**-rng.uniform(1,6))
    M=K[1:m+1,1:m+1]; x=K[1:m+1,0]; L=K[1:m+1,m+1:]; F=M-M@M; S=0; tot=0; val=0; mean=np.zeros((m,m),complex)
    for z in itertools.product((0,1),repeat=m):           # z=1 means a zero is seen
        Q=M-np.diag(z); p=((-1)**sum(z)*np.linalg.det(Q)).real
        N=np.linalg.inv(Q); tot+=p; mean+=p*(N@F@N); val+=p*np.linalg.norm(L.conj().T@N@x)
    id_err=max(id_err,abs(tot-1),np.abs(mean-np.eye(m)).max())
    worst=min(worst,(1-val/np.linalg.norm(x))*10*m*m)
print("identity error %.1e; smallest (1 - ratio)*10 m^2 = %.2f (must be >= 1)"%(id_err,worst)); assert worst>=1
h=lambda p:0. if p<1e-14 or p>1-1e-14 else -p*math.log(p)-(1-p)*math.log(1-p)
def condH(K,w):                                          # H(last | previous w), stationary-like window
    M=K[-w-1:,-w-1:]; out=0.
    def go(p,A):
        nonlocal out
        x=min(max(A[0,0].real,0),1)
        if len(A)==1: out+=p*h(x); return
        for bit,q in ((1,x),(0,1-x)):
            if q*p>1e-14: go(p*q,A[1:,1:]-np.outer(A[1:,0],A[0,1:])*(1/x if bit else -1/(1-x)))
    go(1.,M); return out
n=16; K=.5*np.eye(n)+.25*(np.eye(n,k=1)+np.eye(n,k=-1))
H=[condH(K,w) for w in range(n)]
for w in (1,3,5,7,9): 
    g=H[w]-H[-1]; lo=4.**-w/(32*(w+1)**3); print("critical path w=%d: %.2e <= loss %.2e <= %.2e"%(w,lo,g,2.**-w)); assert lo<=g<=2.**-w
