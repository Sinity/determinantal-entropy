# How pairs control the entropy of a determinantal process

**Sinity · 28 December 2026 · Research preprint**

[Paper (PDF)](pairs-entropy.pdf) · [LaTeX](pairs-entropy.tex) · [Programs](programs/)

The total correlation *D* of random bits is the entropy that they lose by being dependent. Let *I*₂ be the sum of the mutual informations of all pairs. In general *D* can be positive when *I*₂ = 0.

- **Finite processes** (Theorem 1). For determinantal processes *I*₂ ≤ *D* ≤ *C* *I*₂ (1 + log₊(*s*/*I*₂)), where *s* is the sum of the variances and *C* an absolute constant, which is not computed. The constant 1 on the left is best possible, and the logarithm on the right is necessary.
- **Stationary processes** (Theorem 2). The same holds per site, and the pair information per site is comparable to the sum of the fourth powers of the Fourier coefficients of the symbol.
- **Largest entropy** (Corollary 3). This answers one half of Question 9.3 of [Lyons and Steif](https://arxiv.org/abs/math/0204324). Among symbols with a given distribution of values the supremum is the entropy of independent bits. A sequence of symbols approaches it exactly if its largest nonzero Fourier coefficient tends to 0.
- **Near a constant** (Theorem 4). There the loss equals the pair information to leading order, and the smallest entropy belongs to intervals.
- **All stationary processes of bits** (Theorem 5). The variances of the counts bound the entropy. The discrete sine process attains the bound, and the bound is stable.

The smallest entropy among symbols with values 0 and 1 is open.

This paper replaces [*Pair information of determinantal processes*](../pair-information.pdf), [*Entropy extremes for a prescribed value distribution*](../entropy-extremes.pdf) and [*The sine process maximizes entropy*](../sine-variance.pdf). Their files stay in place.

## Proof status

**All results have written proofs. Nothing is in Lean.** Theorem 4 uses two published theorems of [Christ and Iliopoulou](https://arxiv.org/abs/1808.08368). The programs compare both sides of the main formulas in floating point arithmetic and are not part of the proofs.

A separate AI session of the same model family read the whole paper and tested its steps with programs of its own. There was no human review, and we make no claim of priority.

## Reproduce

From the root of the repository, with Python 3.10 or later and NumPy:

```sh
for f in pairs-entropy/programs/*.py; do python3 -IB "$f"; done
```

This takes a few seconds. To typeset the paper, run `pdflatex pairs-entropy.tex` three times in this folder.

AI systems developed the arguments, programs and text under Sinity's direction. Text is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and code under Apache 2.0.
