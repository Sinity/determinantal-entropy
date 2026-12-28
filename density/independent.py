"""Cross-check the upper certificate by directly summing over independent supersets.
Cross-check exact *unmarked* cylinders at the lower density up to a finite length.
Neither check imports the other two verifiers."""
from collections import defaultdict
from pathlib import Path
import sys
def masks(n):
    if n<=0:
        yield 0
    else:
        yield from masks(n-1)
        for mask in masks(n-2): yield mask+(1<<(n-1))
def shapes(k,s):
    out=[]
    while s:
        j=prev=s&-s
        shape=0
        while s and (s&-s)<=prev*(1<<k):
            prev=s&-s
            shape|=prev//j
            s-=prev
        out.append(shape)
    return tuple(sorted(out))
def upper(src,k):
    header,*body=Path(src).read_text().splitlines()
    h,d=map(int,header.split())
    n=len(body[0].split()[0])
    if not 0<h<d or k<=0:raise ValueError("header")
    D={}
    for line in body:
        u,w=line.split()
        if set(u)-set("01") or "11" in u or len(u)!=n or int(w)<=0 or int(u,2) in D:raise ValueError("row")
        D[int(u,2)]=int(w)*(-1)**u.count('1')
    weights=defaultdict(int)
    # A signed zeta transform on the down-set of independent subsets.
    arr=dict.fromkeys(masks(n),0)
    arr.update(D)
    for i in range(n):
        v=1<<i
        for z in arr:
            if z&v: arr[z]+=arr[z^v]
    for z,b in arr.items():
        if b:
            s=shapes(k,z)
            r=s.count(1)
            weights[s[r:]]+=(-1)**z.bit_count()*b*h**r*d**((n+1)//2-r)
    total=weights.pop(())+sum(max(0,b) for b in weights.values())
    if total>=0:raise ValueError(total)
    print('k',k,'p',h,'/',d,'tests',len(D),'independent supersets',len(arr),'integer upper bound',total)
def lower(n=19):
    # The moment on a length-r chain is p*(w*a^(r-1)+(1-w)*b^(r-1)).
    # Take D large enough for p,w,a,b and D^(2n) as common denominator.
    D=10**7
    p,w,a,b=3604230,377570,673905,5000000
    M=[0]+[p*(w*a**(j-1)+(D-w)*b**(j-1))*D**(j-1) for j in range(1,n+1)]
    arr={}
    for z in masks(n):
        v=D**(2*(n-z.bit_count()))
        for j in shapes(2,z):v*=M[j.bit_count()]
        arr[z]=v
    for i in range(n):
        v=1<<i
        for z in arr:
            if z&v: arr[z^v]-=arr[z]
    if min(arr.values())<0 or sum(arr.values())!=D**(2*n):
        raise ValueError('bad cylinder')
    print('Unmarked lower check',len(arr),'admissible words of length',n,'minimum',min(arr.values())/D**(2*n))
if __name__=='__main__':
    if len(sys.argv)>1:
        upper(sys.argv[2],int(sys.argv[1]))
    else:
        lower()
        upper(Path(__file__).with_name('upper3.txt'),3)
        upper(Path(__file__).with_name('upper.txt'),2)
