# SPDX-License-Identifier: Apache-2.0
# Copyright 2026 Sinity

"""Optional partial-observation check. Run beside exteriors.py with Python 3.9+.

Visit all 3^8 masks on the eight neighbours of site zero, for each of
three laws. In each pair of digits read left then right, moving outwards.
A star withholds that site. At a fixed inner mask the outer sites may be
observed, omitted, or mixed. All ranges refer only to this finite test.
"""

from fractions import Fraction
from pathlib import Path
from runpy import run_path

base = run_path(str(Path(__file__).with_name("exteriors.py")))
masses, require = base["masses"], base["require"]


def explore(scale, coeff, critical=False):
    radius = 4
    p = masses(2 * radius + 1, scale, coeff)
    sites = [radius + sign * d for d in range(1, radius + 1) for sign in (-1, 1)]
    pairs = []
    for w in range(1 << len(sites)):
        mask = sum(((w >> j) & 1) << site for j, site in enumerate(sites))
        pairs.append((p[mask], p[mask | (1 << radius)]))
    # Each leaf returns a singleton interval. Its width is exactly zero.
    maxima = {(radius, "any"): (Fraction(0), "0" * (2 * radius))}
    leaves = 0

    def visit(word, data):
        nonlocal leaves
        if len(data) == 1:
            leaves += 1
            absent, present = data[0]
            q = Fraction(present, absent + present)
            return q, q
        zero, one = data[::2], data[1::2]
        star = [(a + c, b + d) for (a, b), (c, d) in zip(zero, one)]
        # Each child returns extrema over the entire remaining ternary tree.
        l0, h0 = visit(word + "0", zero)
        l1, h1 = visit(word + "1", one)
        ls, hs = visit(word + "*", star)
        require(l1 <= min(l0, ls) and h0 >= max(h1, hs))
        if len(word) % 2 == 0:
            n = len(word) // 2
            width = h0 - l1
            for group in (["any"] if "*" in word else ["any", "full"]):
                key = (n, group)
                if key not in maxima or width > maxima[key][0]:
                    maxima[key] = (width, word)
            if critical:
                u = Fraction(radius - n, radius - n + 1)
                side = u / (2 * ((n + 1)**2 - (n * u)**2))
                unbroken = sum("*" not in word[j::2] for j in (0, 1))
                require(width <= unbroken * side)
                if "0" not in word:
                    require(width == unbroken * side)
        return l1, h0

    visit("", pairs)
    require(leaves == 3**len(sites))
    for n in range(radius):
        w, mask = maxima[n, "any"]
        full, _ = maxima[n, "full"]
        require(w >= full and w >= maxima[n + 1, "any"][0])
        print(f"  n={n} max={w} mask={mask!r} full={full}")


if __name__ == "__main__":
    print("(1+x)/2")
    explore(4, (2, 1), critical=True)
    print("(2+3x-x^3)/4")
    explore(32, (16, 9, 0, -1))
    print("(27x^3+27x^2-27x+5)/32")
    explore(256, (148, -27, 54, 27))
    print("All ternary checks passed.")
