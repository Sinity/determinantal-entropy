"""Exact rectangular rank witnesses. Standard library only."""
from fractions import Fraction as Q

def det(rows):
    a = [list(map(Q, row)) for row in rows]
    n = len(a)
    for k in range(n):
        if not a[k][k]:
            for i in range(k+1,n):
                if a[i][k]:
                    a[k],a[i] = a[i],[-x for x in a[k]]
                    break
            else:
                return Q(0)
        for i in range(k+1,n):
            c = a[i][k] / a[k][k]
            for j in range(k,n):
                a[i][j] -= c*a[k][j]
    result = Q(1)
    for i in range(n):
        result *= a[i][i]
    return result

def density(x,y,lo,hi):
    # Integrate the squared three-point Vandermonde in the third coordinate.
    c = [Q(1)]
    for p in (x,x,y,y):
        c = [a-p*b for a,b in zip([0]+c, c+[0])]
    return (x-y)**2 * sum(t*(hi**k-lo**k)/k for k,t in enumerate(c,1))

for r in range(1,11):
    s = (r+2)**2-2
    v = det([[(i+j)**s for i in range(1,6)] for j in range(1,6)])
    assert v and (r != 1 or v == 2824305564315665203200)
print("Power matrices invertible for gaps 1 through 10")

for omitted in range(3):
    def pair(x,y):
        a,b = sorted((x,y))
        u = [Q(0),a,b,Q(1)]
        return density(x,y,u[omitted],u[omitted+1])
    v = det([[pair(Q(2*i+2,11),Q(2*j+1,11)) for j in range(5)] for i in range(5)])
    assert v
    print("Omitted rank",omitted+1,"cross determinant",v)

for n in (5,10,20):
    x = [Q(2*i+2,2*n+1) for i in range(n)]
    y = [Q(2*i+1,2*n+1) for i in range(n)]
    a = [[density(i,j,j,Q(1))-density(i,j,max(i,j),Q(1)) for j in y] for i in x]
    assert all((a[i][j]>0 if i>=j else a[i][j]==0) for i in range(n) for j in range(n))
    assert det(a)>0
print("Positive triangular differences at sizes 5, 10, 20")
