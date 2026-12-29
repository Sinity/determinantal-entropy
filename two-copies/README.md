# Two independent copies of a Markov chain

**Sinity · 29 December 2026 · Research preprint**

[Paper (PDF)](two-copies.pdf) · [LaTeX](two-copies.tex) · [Checks](check.py) · [Lean](lean/)

Run two copies of a stationary Markov chain independently and at the same time. The paper treats two questions from MathOverflow about such pairs.

- **The right spectral gap** ([question 430055](https://mathoverflow.net/questions/430055)). If one chain has a positive right gap, the pair can have none, as was known from Lean disproofs by [SulkBash](https://github.com/lefttosolve2/open-math-agents/pull/135452) and [julianibarz](https://github.com/lefttosolve2/open-math-agents/pull/142726). The paper gives a formula for the gap of the pair and shows that more than two copies do not lower it further. If a single chain has a positive gap, the gap of the pair is zero exactly when the states can be labelled in a cycle so that almost every step advances the label by one. In general the two quantities bound each other, with explicit constants.
- **The variance from a point** ([question 58275](https://mathoverflow.net/questions/58275)). For an eigenfunction *f*, does the variance of *f*(*X*ₜ) always grow if the chain starts at a fixed state? It does not. [James Martin](https://mathoverflow.net/questions/58241/is-the-variance-of-a-test-function-of-a-markov-chain-always-increasing#comment146264_58241) suggested examples with two states, [etaubman](https://github.com/lefttosolve2/open-math-agents/pull/21191) gave an explicit one, and [Genbox](https://github.com/lefttosolve2/open-math-agents/pull/26965) proved the failure in Lean. For random walks on sign vectors in which single signs have the largest nontrivial eigenvalue *r* < 1, and all products of several signs have smaller nonnegative ones, the paper finds exactly when the variance grows for every eigenfunction of *r* and every start. A reversible chain with four states has positive eigenvalues, a simple largest nontrivial one and an eigenfunction that is zero at the start, and the variance still falls at some time. No reversible chain with fewer states and nonnegative eigenvalues does this from a zero of the eigenfunction.

We claim no priority for either negative answer.

## Proof status

**The theorems have written proofs. Lean proves only the example with four states**, in discrete time: `MO58275.counterexample` in [`Variance.lean`](lean/Variance.lean) for rational numbers, and `chain`, `witness`, `positive` and `principal` for ordered fields. They cover the reversible chain, its positivity, the eigenvalue 77/120, the variances 0, 1/2, 137/240 and 590831/1123200, and that the example uses the largest nontrivial eigenvalue. Also in the file are an example with two states and one with five states in a cycle. That four states are necessary, everything in continuous time and the statements on sign vectors are not in Lean.

A separate AI session checked all proofs, compared the Lean statements with the text and ran the checks again. The file was compiled anew with Lean 4.37.1 by the session that wrote the paper. Its theorems use at most the axioms `propext`, `Classical.choice` and `Quot.sound`. Another AI session checked the credits to earlier work. There was no human review.

## Reproduce

```sh
python3 check.py        # Python 3.10 or later, exact fractions, under a second
bash lean/check.sh      # Lean 4.37.1 without Mathlib
```

To typeset the paper, run `pdflatex two-copies.tex` three times in its folder.

AI systems developed the arguments, programs and text under Sinity's direction. Text is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and code under Apache 2.0.
