# The sharp power for long-run variance on the half-integer lattice

Sinity · 29 December 2026 · Research preprint · [Paper (PDF)](variance.pdf) · [LaTeX](variance.tex)

Take a stationary random sequence with mean zero whose values are half-integers, such as −3/2 or 1/2. Suppose that it is
*one-dependent*: its restrictions to any two sets of places at distance greater than one are independent. The variance of
the sum of *m* successive values then grows like *m* times a constant, the **rate**. How small can the rate be?

**Theorem 1.** Let *m*(*B*) be the least rate among such sequences with values of absolute value at most *B*. For all
sufficiently large *B*,

> 1/(384*B*²) ≤ *m*(*B*) ≤ *C*(log *B*)⁴/*B*².

So the power *B*⁻² is sharp. Whether the logarithms are needed is **open**. For all large *V* there are also bounded examples
with variance at most *V* and rate at most *C*(log *V*)³/*V*.

**Proposition 2.** For every such sequence with finite variance *S* the rate is at least 1/(384*S*).

An inequality of this kind, with the constant 1/(25π⁴), is due to David Ganz, see
[*Finitely dependent nets in every dimension*](https://hexagonmath.org/pdf/2612.08166v1), version 1, Lemma 11.2.

The result is about sequences of numbers. It gives no construction of a matching in the plane.

## Proof status and credits

The [Lean proof](lean/) establishes Proposition 2 and the lower bound for every feasible rate under the bound B.
The construction, attainment and the sharp exponent have written proofs in this edition.
Anthropic Claude formalized the lower bound. OpenAI Codex compared its statements with the paper and prepared the Lean edition.
The PDF predates this formalization.

Separate AI sessions reviewed the whole paper and the
construction in it. There was no human review, and we make no claim of priority. Sinity directed the research. OpenAI Codex
contributed to the construction, proofs, checks and writing.

## Build

```sh
export SOURCE_DATE_EPOCH=1798502400 FORCE_SOURCE_DATE=1 TZ=UTC
for pass in 1 2 3; do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode variance.tex || exit 1
done
```

This needs pdfLaTeX with Latin Modern, the AMS packages, geometry, microtype and hyperref. The supplied PDF was made with
pdfTeX 1.40.26 (TeX Live 2025/dev/Debian). Other TeX versions may produce different bytes.
