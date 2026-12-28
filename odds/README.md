# Formal supplement to When is determinantal prediction continuous?

> The paper that this page belongs to is now part of [*When is determinantal prediction continuous?*](../continuity/). The files here stay as they were. The new paper has the same title.

[Paper](../odds.pdf) · [TeX](../odds.tex) · [Lean source](AlmostEndpoints.lean) · [Check](check.sh) · [Finite example](plane.py)

Sinity, 28 December 2026. AI systems developed the arguments, formal
proofs and text under Sinity’s direction. No independent human review.
The paper has written proofs. This supplement verifies individual
implications, using the namespace `AlmostEndpoints`.

| Statement in the paper | Lean declarations | Inputs that remain on paper |
| --- | --- | --- |
| Lemma 4, dimension count | `rank_bound`, `usable` | Construction of the coefficient maps and injectivity on usable sites |
| Lemma 4, trace inequalities | `inside`, `box` | Total rank, projection comparison, partition sizes and the two trace bounds |
| Lemma 4, stationary defects | `vanishing` | Equal means, integrability, nonnegativity and arbitrarily small box averages |
| Theorem 1, last step of sufficiency | `support_transfer`, `reciprocal`, `collapse`, `endpoints` | Calibration, feasibility for the actual colour, the one-sided bounds, residual membership, unit pairing and totality for one filling |
| The rest of Theorem 1, Theorem 2, Lemma 3, Proposition 5, Corollary 6, Proposition 7 and all examples | Written proofs only | No formalization of the process or its continuity |

## Matching the hypotheses

For the finite estimates, take the inner cube as the domain index set
and the forbidden sites in the outer cube as the codomain index set.
The map C reads the forbidden coefficients after multiplying by the
witness polynomial. On the kernel, R reads the usable coordinates.
These determine the product, hence the input by injectivity of multiplication.
In `inside`, use the deterministic inside and outside traces as mass
and leak, and the inside trace of the allowed projection as tr.
The two inputs to `box` then use the deficits from the full cube size,
including both boundary and leakage losses. Apply `vanishing` separately
to the complementary projection diagonal and the missing-site indicators.

In `endpoints`, take the full sample space, pull the two exterior
feasibility events back to it as P and N, use the conditional probability
as p and the actual bit as c. Calibration means equality of the two
integrals on each corresponding failure event. The subspace M and the
vectors u and v are those of Section 3, with zero used for a missing
residual. The predicate `Fills M u` says that only the zero vector in M
is perpendicular to u. One filling suffices. For example, with a constant
symbol 1/5 the two residual lengths are 2 and 1/2. Unit pairing alone
would also allow (1,0) and (1,1) in the complex plane, where the proposed
endpoints are 1/2 and 2/3 and neither vector fills the plane.

## Reproduction

Use the [repository instructions](../README.md#reproduce-the-checks)
to prepare Mathlib at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`
with Lean 4.37.1. From that Mathlib checkout run

```sh
lake env bash ../odds/check.sh
```

The script compiles a fresh copy with one thread and checks the five
axiom reports covering the nine declarations above, including their
dependencies. Each must report exactly `propext`, `Classical.choice`
and `Quot.sound`. For the separate rational check run
`python3 -IB odds/plane.py` from the repository root with Python 3.9+.

Text CC BY 4.0. Code Apache 2.0.
