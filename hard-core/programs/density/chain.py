"""Build and verify a stationary two-dependent binary process, in rational arithmetic.
The verifier needs only chain.txt. The generator is an optional untrusted step.
"""
from pathlib import Path
from fractions import Fraction as Q
import sys
TARGET=Q(360423,1000000)
DEFAULT=Path(__file__).with_name('chain.txt')
def insist(ok,msg):
    if not ok: raise ValueError(msg)
def verify(src=DEFAULT):
    lines=Path(src).read_text().splitlines()
    n=int(lines[0])
    P=[{} for _ in range(n)]
    for line in lines[1:]:
        a,b,v=line.split()
        i,j=int(a),int(b)
        insist(0<=i<n and 0<=j<n and j not in P[i] and Q(v)>0,'invalid arc')
        P[i][j]=Q(v)
    insist(n>=2 and all(sum(row.values())==1 for row in P),'stochasticity')
    def advance(x):
        y=[Q(0)]*n
        for i,v in enumerate(x):
            if v:
                for j,u in P[i].items(): y[j]+=v*u
        return y
    marks=[]
    for i in (0,1):
        x=[Q(i==j) for j in range(n)]
        mark=[]
        for r in range(1,n+4):
            x=advance(x)
            mark.append(tuple(x[:2]))
        marks.append(mark)
    w=Q(37757,10**6)
    reset=(TARGET*w,TARGET*(1-w))
    insist(all(v[0]==(0,0) for v in marks),'adjacency')
    insist(all(v[r-1]==reset for v in marks for r in range(3,n+4)),'return matrix')
    a,b=Q(673905,10**7),Q(1,2)
    insist(marks[0][1]==(a,0) and marks[1][1]==(0,b),'lag 2')
    insist(w*(1-w)*(a-b)**2>0,'nonrenewal')
    print(n,'states,',len(lines)-1,'positive arcs. All row sums 1. No adjacent marks.')
    print('Restricted powers 3 through',n+3,'agree. Density',TARGET,'Covariance of successive gap-two indicators',float(w*(1-w)*(a-b)**2))
    return P
def solve(A,y):
    # Unique solution of a consistent rectangular system.
    width=len(A[0])
    M=[list(map(Q,[*a,b])) for a,b in zip(A,y)]
    for j in range(width):
        k=next(i for i in range(j,len(M)) if M[i][j])
        M[j],M[k]=M[k],M[j]
        M[j]=[x/M[j][j] for x in M[j]]
        for i in range(len(M)):
            if i!=j:
                M[i]=[x-M[i][j]*z for x,z in zip(M[i],M[j])]
    insist(all(not any(row) for row in M[width:]),'inconsistent')
    return [M[i][-1] for i in range(width)]
def build():
    p,w,a,b=TARGET,Q(37757,10**6),Q(673905,10**7),Q(1,2)
    U=[(1,0,0,1),(0,)*4,(a,0,0,b)]+[(p*w,p*(1-w))*2]*24
    F=[(0,)*4]
    for n in range(1,len(U)):
        F.append(tuple(U[n][2*i+j]-sum(F[s][2*i+t]*U[n-s][2*t+j]
                     for t in (0,1) for s in range(1,n)) for i in (0,1) for j in (0,1)))
    def tail(i,r):return 1-sum(F[s][2*i+j] for s in range(1,r+1) for j in (0,1))
    def seq(i,r):return [F[r+s][2*i+j] for s in range(1,6) for j in (0,1)]
    R=(7,14)
    supports=[[(0,2),(1,1),(1,3),(1,5),(1,6)],[(0,1),(0,5),(1,1),(1,3),(1,4)]]
    states=[(i,r) for r in range(max(R)) for i in (0,1) if r<R[i]]
    lines=[str(len(states))]
    for t,(i,r) in enumerate(states):
        def arc(dest,v):
            if v:lines.append(f'{t} {states.index(dest)} {Q(v)/tail(i,r)}')
        for j in range(2):arc((j,0),F[r+1][2*i+j])
        if r+1<R[i]:arc((i,r+1),tail(i,r+1))
        else:
            S=supports[i]
            lam=solve(list(zip(*(seq(*z) for z in S))),seq(i,r+1))
            for z,c in zip(S,lam):arc(z,c*tail(*z))
    return '\n'.join(lines)+'\n'
if __name__=='__main__':
    if '--generate' in sys.argv:
        print(build(),end='')
    else:
        verify()
        if '--rebuild' in sys.argv:
            insist(build()==DEFAULT.read_text(),'regeneration mismatch')
            print('regeneration matched')
