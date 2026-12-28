"""Exact square certificate, checked by scanning one bit at a time."""
from collections import defaultdict
from fractions import Fraction
from pathlib import Path
import json
import sys


def expand(bits):
    # State: sorted closed runs, length of the open run (0 if none),
    # and whether the most recently read site was selected.
    states = {((),0,False):1}
    for b in bits+"XX":
        nxt = defaultdict(int)
        for (closed,j,occupied), value in states.items():
            if b!="1":
                if j and not occupied:
                    nxt[tuple(sorted(closed+(j,))),0,False] += value
                else:
                    nxt[closed,j,False] += value
            if not occupied and b!="X":
                nxt[closed,j+1,True] += value if b=="1" else -value
        states = nxt
    return {runs:v for (runs,j,occupied),v in states.items()}


def require(ok):
    if not ok:
        raise ValueError("invalid input or no contradiction")


def check(path):
    data = json.loads(Path(path).read_text())
    n, p = data["n"], Fraction(data["p"])
    require(type(n)==int and n>0 and 0<p<1)
    coeff = defaultdict(Fraction)
    mass = 0
    for bits, wt in data["words"].items():
        require(len(bits)==n and set(bits)<=set("01") and "11" not in bits)
        require(type(wt)==int and wt>0)
        mass += wt
        for runs,value in expand(bits).items():
            ones = runs.count(1)
            coeff[runs[ones:]] += wt*value*p**ones
    for s in data["sq"]:
        require(type(s["weight"])==int and s["weight"]>=0)
        scale = Fraction(s["weight"],10**32)
        for i,(u,a) in enumerate(s["terms"]):
            require(type(a)==int and all(type(j)==int and j>=2 for j in u))
            for k,(v,b) in enumerate(s["terms"][:i+1]):
                require(sum(2*j+1 for j in u+v)-2<=n)
                coeff[tuple(sorted(u+v))] += (1 if i==k else 2)*a*b*scale
    c = coeff.pop((),0)
    error = sum(a*p**sum((j+1)//2 for j in u) for u,a in coeff.items() if a>0)
    require(mass>0 and c+error<0)
    bound = (c+error)/mass
    print(n, p, len(data["words"]),len(data["sq"]), "upper",bound, float(bound))
    return bound


if __name__=="__main__":
    for src in sys.argv[1:] or [Path(__file__).with_name("square.json")]:
        check(src)
