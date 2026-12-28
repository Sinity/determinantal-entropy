"""Exact rational cone test for the three-dependent construction."""
from fractions import Fraction as Q
def check(ok):
    if not ok: raise ArithmeticError('failed three-dependent certificate')
def mul(A,B):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*B)] for row in A]
def certify():
    p,w,a,b,c,d,e,f,g,h=[Q(q,10**7) for q in (
        3817000,8266906,4994249,766383,2804596,77068,2630881,798341,3962968,427152)]
    check(p==Q(3817,10000) and 0<w<1)
    U=[(1,0,0,1),(0,)*4,(a,b,c,d),(e,f,g,h)]+[(p*w,p*(1-w))*2]*48
    F=[(0,)*4]
    for n in range(1,len(U)):
        F.append(tuple(U[n][2*i+j]-sum(F[s][2*i+t]*U[n-s][2*t+j]
                 for t in (0,1) for s in range(1,n)) for i in (0,1) for j in (0,1)))
    check(all(min(v)>0 for v in F[2:]) and not any(F[1]))
    # B=I+Az^2+Cz^3. D=(1-z)det(B)+pz^4 pi adj(B) 1.
    det=[1,0,a+d,e+h,a*d-b*c,a*h+d*e-b*g-c*f,e*h-f*g]
    adj=[1,0,w*(d-b)+(1-w)*(a-c),w*(h-f)+(1-w)*(e-g)]
    D=[x-y+p*t for x,y,t in zip(det+[0],[0]+det,[0]*4+adj)]
    check(D[0]==1 and D[7]!=0)
    def char(r):return sum(u*Q(r,100)**(7-i) for i,u in enumerate(D))
    for l,r in [(16,18),(30,32),(40,41)]:check(char(l)*char(r)<0)
    for n in range(8,len(F)):
        for j in range(4):check(sum(D[i]*F[n-i][j] for i in range(8))==0)
    # Newton polynomials P_i(x) = product_{j<i}(x-c_j), lowest coefficient first.
    shift=[Q(x,100)for x in [32,15,15,10,10,10]]
    B=[[1]+[0]*6]
    for t in shift:
        B.append([u-t*v for u,v in zip([0]+B[-1][:-1],B[-1])])
    R=[[0]*7 for _ in range(7)]
    for i,t in enumerate(shift):R[i][i]=t;R[i][i+1]=1
    # Express xP6 modulo x^7 D(1/x).
    vals=[u-v for u,v in zip([0]+B[6][:-1],D[:0:-1])]
    for i in reversed(range(7)):
        R[6][i]=vals[i]
        vals=[x-R[6][i]*y for x,y in zip(vals,B[i])]
    check(not any(vals))
    # C shifts a window (f_n,...,f_{n+6}) of a solution of Q(E)f=0.
    # Check the conjugacy on every input, independently of the test vectors.
    C=[[int(j==i+1) for j in range(7)] for i in range(6)]
    C.append([-v for v in D[:0:-1]])
    check(mul(R,B)==mul(B,C))
    P=R
    for _ in range(3):P=mul(P,P)
    check(min(map(min,P))>0)
    for n in range(38,46):
        Y=mul(B,F[n:n+7])
        check(min(map(min,Y))>0)
        if n<45:check(mul(R,Y)==mul(B,F[n+1:n+8]))
    print('3-dependent p =',p,'F2..F51 positive, transformed starts 38..45 positive, R^8 positive.')
    return U,F
if __name__=='__main__':certify()
