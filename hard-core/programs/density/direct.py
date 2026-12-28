"""Independent integer replay by splitting off the leftmost component.
A shape is its ordered tuple of short gaps. The empty tuple is a singleton.
"""
from collections import Counter
from functools import cache
from pathlib import Path


@cache
def expand(k, word):
    if not word:
        return {(): 1}
    counts = Counter()
    if word[0] == "0":
        counts.update(expand(k, word[1:]))

    # Place a component starting at zero. Either terminate after k
    # excluded sites, or choose another occupied site within k.
    def grow(pos, shape, sign):
        if word[pos] == "0":
            sign = -sign
        if "1" not in word[pos+1:pos+k+1]:
            for rest, value in expand(k, word[pos+k+1:]).items():
                counts[tuple(sorted(rest+(shape,)))] += sign*value
        for gap in range(2,k+1):
            if pos+gap < len(word) and "1" not in word[pos+1:pos+gap]:
                grow(pos+gap, shape+(gap,), sign)
    grow(0, (), 1)
    return counts


def check(k, name, n, h, d, expected):
    header, *lines = Path(__file__).with_name(name).read_text().splitlines()
    if list(map(int,header.split())) != [h,d]:
        raise ValueError(header)
    coeff = Counter()
    for line in lines:
        word, wt = line.split()
        if len(word)!=n or int(wt)<=0 or set(word)-set('01') or '11' in word:
            raise ValueError(line)
        for shapes, count in expand(k,word).items():
            r = shapes.count(())
            coeff[shapes[r:]] += count * int(wt) * h**r * d**((n+1)//2-r)
    constant = coeff.pop(())
    excess = sum(v for v in coeff.values() if v>0)
    print(k, 'constant',constant,'positive sum',excess,'total',constant+excess)
    if constant+excess != expected or expected>=0:
        raise ArithmeticError('certificate mismatch')


if __name__ == '__main__':
    check(2,'upper.txt',28,181,500,-25392834733604096381753204973812500000000)
    check(3,'upper3.txt',16,2,5,-3841875)
