# The sharp tail cost of deterministic coordinate erasures

Sinity · 29 December 2026 · Research preprint · [Article](paper.pdf) · [LaTeX source](paper.tex)

Companion to [Convex hulls of random walk endpoints](../walk-hulls/).

A walk whose steps have mean zero can look for a long time as if it drifted to one side, until a rare large step
arrives. This can keep several independent walks away from zero. A *deterministic schedule* chooses in advance,
for every interval of time, one coordinate and the rare negative steps in it that are ignored. It has to pass two tests.
The probabilities that an ignored step occurs must have a finite sum, and the drift that remains must keep up with the
fluctuations.

**Theorem 1.** Let λ₁, …, λᵣ be positive shares with sum one, *r* ≥ 2, and let the tail of coordinate *i* have the
power *q*ᵢ = 2/(1 + λᵢ) and at most the coefficient *c*ᵢ at the scale √(log *x* · log log *x*) in the exponent. Put
*C* = Σ 2*c*ᵢ*q*ᵢ^(−3/2).

- If such a schedule exists, then *C* ≥ 2√χ. Here χ depends only on the shares. It is the infimum in a periodic
  optimization problem, a special case of classical cyclic lot sizing.
- If *C* > 2√χ, there are independent centred integer coordinates with these tails and a schedule. For every fixed
  finite number of independent walks, the convex hull of their positions at the same time almost surely tends to
  infinite distance from zero.

For equal shares χ = (*r* − 1)/2, and the bound is attained.

The constant is sharp **for this method only**. The article makes no claim about other ways in which walks can
escape.

## Proof status and credits

All results have written proofs. There is no formal verification. A separate AI session reviewed the four source files.
There was no human review, and we make no claim of priority.

Keivan Karai asked [the question](https://mathoverflow.net/questions/457939) about convex hulls of walks. Tomás Correia
found [the first planar example](https://doi.org/10.5281/zenodo.24796362) and the idea of leaving out rare steps over
whole intervals. The periodic cost comes from cyclic lot sizing, see
[Grigoriev, Kreuzen and Oosterwijk](https://doi.org/10.1007/s10951-020-00645-8). The proofs are AI work in the Sinity
project. The last section of the article gives the details.

## Build

The article consists of `paper.tex`, `statement.tex`, `lower.tex` and `construction.tex`. In this directory run

```sh
export SOURCE_DATE_EPOCH=1798502400 FORCE_SOURCE_DATE=1 TZ=UTC
for pass in 1 2 3; do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode paper.tex || exit 1
done
```

It needs pdfLaTeX with Latin Modern, the AMS packages, geometry, microtype, xcolor and hyperref. Other TeX versions may
produce different bytes. The supplied PDF was made with pdfTeX 1.40.26 (TeX Live 2025/dev/Debian).
