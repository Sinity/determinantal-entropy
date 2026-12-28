# Density bounds for finitely dependent hard-core processes on the line

> The paper that this page belongs to is now part of [*How dense can a finitely dependent hard-core process be?*](../hard-core/). The files here stay as they were.

Sinity · Research preprint, version 2 · 28 December 2026

[Paper](density.pdf) · [LaTeX source](density.tex) · [Lean supplement](Density.lean)

For stationary binary processes on the integers with no adjacent ones, write M(k) for the largest marginal under independence of any two sets at distance greater than k. We obtain

- 0.360423 ≤ M(2) < 0.3615
- 0.3817 ≤ M(3) < 0.4

The unrestricted optima and uniqueness remain open. The paper also determines the unique extremizer in a class with geometric alternating runs from the first step, proves completeness of a linear window relaxation and gives a strict separation by five squares on 28 sites.

## Exact checks

Run `sh check.sh` here with Python 3.10 or later and sha256sum. No solver or external Python package is required. Do not disable assertions. All strict inequalities in the checks use exact integers, rational numbers or outward-rounded integer intervals. Floating-point output is for display.

| Test | Files | Scope |
|---|---|---|
| Two-dependent lower | chain.py, chain.txt | Verify a 21-state rational transition matrix and the restricted powers through 24. The optional generator runs under --rebuild. |
| Three-dependent lower | three.py | Check the finite prefix, companion conjugacy, eight starting columns per sequence and positivity of the eighth power. |
| Geometric threshold | runs.py | Check polynomial identities, isolate the cubic root, test the two sequences and all 16 cone rays. The proof explains the exact zeros. |
| Ordinary upper tests | direct.py, independent.py, upper.txt, upper3.txt | Two summations of the weighted word probabilities. The range-two test at 0.362 is superseded by the square bound. |
| Strengthened upper tests | square.py, verify.py, square.json, separation.json | Independent left-to-right state propagation and first-run recursion. The JSON weights for squares are scaled by 10⁻³². |
| Strict separation | window.py, check_pseudo.py, pseudo.json | Two inversions give 832040 strictly positive admissible word weights at density 0.36185 on 28 sites. Five square inequalities exclude that same density and width. |

For a new JSON witness, use both `python3 -B square.py FILE` and `python3 -B verify.py FILE`. A successful upper test certifies the rational target in the file. The paper proves why the finite tests suffice.

## Formal scope

Use Lean 4.37.1 in a mathlib project at commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` (v4.37.1). From that project run `lake env lean -j1 /absolute/path/to/Density.lean`.

- `Density.rootSigns`, `cubicDrop` and `remainder` prove the endpoint signs, quantitative decrease on the relevant interval and the uniform polynomial estimate.
- `Density.sharp` forces equality from the seven real inequalities, assuming a cubic root s ≥ 0.35775 and p ≥ s. `Density.sharpOfRecurrence` derives the four sandwich tests from nonnegative recurrence coefficients and v > 0. The output is p = s, r = 1/2, 8pv = 1.
- `Density.block` proves induction for a prefix and an invariant returning after a block. It does not evaluate the concrete cone.

The printed axiom reports use only propext, Classical.choice and Quot.sound or a subset. Existence of the cubic root, the probabilistic reductions, construction of the laws, the numerical certificates and the linear completeness argument remain outside Lean. This is a partial formalization.

AI systems developed the arguments, code, formal proofs and text under Sinity's direction. No independent human review is claimed. Text under CC BY 4.0, code under Apache 2.0.

Version 2 replaces the original 32-site upper certificate with [212 words and eight squares on 34 sites](square.json). The [first version](https://github.com/Sinity/determinantal-entropy/tree/76389cc035d073ce5ce579278495c23e0f57b198/density) proved M(2) < 0.3616. The 28-site separation, lower constructions, range-three bounds and Lean supplement are unchanged.
