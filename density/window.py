"""Check the ordinary window by recursively peeling the rightmost site.
Use Fibonacci rank (all words ending in 0 first, then those ending in 01).
"""
from fractions import Fraction
from pathlib import Path
import json

def check():
    data = json.loads(Path(__file__).with_name("pseudo.json").read_text())
    p = Fraction(data["p"])
    n,D = data["n"],data["d"]
    if n!=28 or p!=Fraction(7237,20000) or D!=10**22:
        raise ValueError("header mismatch")
    Y = {tuple(t):v for t,v in data["values"]}
    if Y[()]!=D or not all(type(v)==int for v in Y.values()):
        raise ValueError("bad table")
    h,d = p.numerator,p.denominator
    powers = [h**i*d**(14-i) for i in range(15)]
    def emit(k,open_run,done):
        # Descend from right to left. At the next free position a 1
        # continues the pending run. A 0 ends it.
        ended = tuple(sorted(done+(open_run,))) if open_run else done
        if k<=0:
            s = ended.count(1)
            yield powers[s]*Y[ended[s:]]
        else:
            yield from emit(k-1,0,ended)
            yield from emit(k-2,open_run+1,done)
    vals = list(emit(n,0,()))
    counts = [1,2]
    for k in range(2,n+1):
        counts.append(counts[-1]+counts[-2])
    def peel(k,begin):
        if k==1:
            vals[begin] -= vals[begin+1]
        if k>=2:
            mid = begin + counts[k-1]
            peel(k-1,begin)
            peel(k-2,mid)
            for i in range(counts[k-2]):
                vals[begin+i] -= vals[mid+i]
    peel(n,0)
    if len(vals)!=832040 or min(vals)<=0 or sum(vals)!=D*d**14:
        raise ArithmeticError("failed word test")
    print("minimum",Fraction(min(vals),sum(vals)))
    print("Y22 - Y2^2", Fraction(D*Y[2,2]-Y[2,]**2,D**2))

if __name__=="__main__":
    check()
