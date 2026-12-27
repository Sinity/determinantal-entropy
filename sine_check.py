"""Numerical checks for sine-variance.tex (floating point, not part of the proof)."""
import numpy as np, itertools, math
rng=np.random.default_rng(1)
def series(p,J=2*10**6):
    j=np.arange(1,J+1); s=2*np.sum((np.sin(np.pi*p*j)/(np.pi*j))**2*np.log(2*np.pi*j))
    return s+ (math.log(2*math.pi*J)+1)/(np.pi**2*J)      # mean tail
def block(K):                                             # word probabilities by conditioning
    n=len(K); H=0.
    out=[(1.,K.copy())]
    for i in range(n):
        new=[]
        for w,M in out:
            x=M[0,0]
            for bit,q in ((1,x),(0,1-x)):
                if w*q<1e-15: continue
                U=M[1:,1:]-np.outer(M[1:,0],M[0,1:])*(1/x if bit else -1/(1-x))
                new.append((w*q,U))
        out=new
    return -sum(w*math.log(w) for w,_ in out)
def sine(p,n):
    d=np.subtract.outer(np.arange(n),np.arange(n)).astype(float); return p*np.sinc(p*d)
def binent(K):
    l=np.clip(np.linalg.eigvalsh(K),1e-300,1); m=np.clip(1-l,1e-300,1); return -np.sum(l*np.log(l)+m*np.log(m))
def Vsine(p,N):
    a=(np.sin(np.pi*p*np.arange(1,N+1))/(np.pi*np.arange(1,N+1)))**2
    V=[0.,p*(1-p)]
    for j in range(1,N): V.append(2*V[-1]-V[-2]-2*a[j-1])
    return np.array(V)
for p in (.5,.3,.1):
    n=13; H=[block(sine(p,m)) for m in (n-1,n)]
    s=series(p); lo=(H[1]-binent(sine(p,n)))/n; up=H[1]-H[0]
    V=Vsine(p,4000); j=np.arange(2,4001)
    E=V[1]*math.log(math.pi)+np.sum(V[2:]*np.log(j*j/(j*j-1.)))
    tail=V[-1]/4000
    print(f"p={p}: series {s:.6f}, energy {E:.6f} (+ tail about {tail:.4f}), bounds {lo:.4f} < h < {up:.4f}")
    assert lo<s<up+1e-9 and 0<s-E<2.5*tail
# energy bound for other processes: iid has infinite energy; hard-core-like renewal and alternating word
print("alternating word: energy",.25*math.log(math.pi)+.25*sum(math.log(j*j/(j*j-1)) for j in range(3,2*10**6,2)),"log2/2 =",math.log(2)/2)
# finite identity for C_N on the marginal of a random mixture of words
N=8
W=rng.dirichlet(np.ones(6)); base=rng.integers(0,2,(6,N*3))
words={}
for w,b in zip(W,base):                                  # stationary: random word on a cycle of 24, random shift
    for s in range(24):
        t=tuple(np.roll(b,s)[:N]); words[t]=words.get(t,0)+w/24
p=sum(q*t[0] for t,q in words.items())
V=[sum(q*sum(t[:j])**2 for t,q in words.items())-(p*j)**2 for j in range(N+1)]
L=lambda j: math.log(2*math.sin(math.pi*j/N))
C=sum(q*(sum(t)*math.log(N)-2*sum(L(b-a) for a,b in itertools.combinations([i for i in range(N) if t[i]],2))) for t,q in words.items())/N
A=[0]+[(1-j/N)*(L(j)+math.log(N)) for j in range(1,N)]+[0]
R=sum(V[j]*(2*A[j]-A[j+1]-A[j-1]) for j in range(1,N))+V[N]*(math.log(N)/N-A[N-1])
print("identity for C_N:",C,R); assert abs(C-R)<1e-12
