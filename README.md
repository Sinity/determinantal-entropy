# Rényi entropy rates of stationary determinantal processes

The one-sided Rényi dimension exists for every measurable symbol with values
in [0, 1] and every real order *q* > 1. Yet the proposed inequality for
finite determinant moments can fail on just two sites. These answer
Remarks 1.3 and 1.4 of [Fan, Liao and Qiu](https://doi.org/10.1016/j.spa.2022.05.009).

[Read the paper (PDF, 7 pages)](rates.pdf) · [LaTeX source](rates.tex) · [Lean proof of Theorem 2](Pair.lean)

## Two sites suffice

Take *h(t)* = 1/4 + cos(2π*t*)/5 and *q* = 101/100. Raise each entry in a
row to the power *q*, then average the four results.

| Determinants | ++ | +− | −+ | −− |
| --- | ---: | ---: | ---: | ---: |
| Two sites together | 621/400 | 379/400 | 379/400 | 221/400 |
| Product of single sites | 25/16 | 15/16 | 15/16 | 9/16 |

The first average exceeds the second by more than 1/4,000,000.
The known inequality for integer orders remains intact.

The limit survives because a block comparison can tolerate a small error
per site. Independent bit flips control the cost of cutting the kernel
into cubes. For each fixed symbol, the resulting entropy rates exist in
every lattice dimension, uniformly in order on each interval [*a*, ∞]
with *a* > 0.

## Proof status

Sinity directed the research. AI systems developed and reviewed the
arguments and wrote the paper and Lean proof. No human mathematical
review is claimed.

Lean checks **Theorem 2** from the Fourier coefficients through the strict
inequality above. The entropy rates, the mutual information argument and
the sharp two-site threshold rely on written proofs. There was no
independent kernel replay.

## Reproduce the checks

From the repository root, with Git and Elan installed, use Lean and
Mathlib 4.37.1. The Mathlib checkout supplies the pinned Lean toolchain.

```sh
git clone --depth 1 --branch v4.37.1 https://github.com/leanprover-community/mathlib4.git mathlib4
cd mathlib4
git rev-parse HEAD
lake exe cache get
lake env lean -j1 ../Pair.lean
```

The expected commit is `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`.
The file prints the statement of `FLQ.counterexample` and the axioms of
that theorem, `FLQ.certificate`, `FLQ.modes` and `FLQ.positive`. Each
reports only `propext`, `Classical.choice` and `Quot.sound`.

To build the paper from the repository root with TeX Live 2025, run
`pdflatex -halt-on-error rates.tex` three times.
