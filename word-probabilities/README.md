# Word probabilities of determinantal processes

**Sinity · 28 December 2026 · Research preprint**

[Paper (PDF)](word-probabilities.pdf) · [LaTeX](word-probabilities.tex) · [Lean](lean/)

A measurable function with values between 0 and 1 on the circle or a torus defines a stationary determinantal process of bits. How are the probabilities of its long words distributed?

- **Entropy rates** (Theorem 1). The Rényi entropy per site converges for every order 0 < *q* ≤ ∞, along every Følner sequence and uniformly away from order zero. Nothing is assumed about the function. This answers Remark 1.3 of [Fan, Liao and Qiu](https://doi.org/10.1016/j.spa.2022.05.009).
- **Likely words** (Theorem 2). As the order goes to 0, the rate tends to an explicit maximum of the binary entropy. It counts the words that are not extremely unlikely.
- **Random frequencies** (Theorem 3). Choose each lattice point independently with probability *t*. The exponentials with the chosen frequencies almost surely span a dense subspace of *L*²(*E*) if *t* ≥ |*E*|, and almost surely do not if *t* < |*E*|.
- **Common words** (Theorem 4). On the line the rates give the length of the longest word that can be read at *k* starting points taken from lists of different sizes. The convergence is in probability.
- **A shortcut that fails** (Theorems 6 and 7). A proposed inequality for finite determinants fails on two sites. The exact threshold for its validity there is order 3/2.

This paper replaces [*Rényi entropy rates of stationary determinantal processes*](../rates.pdf), [*Random exponentials at critical density*](../random-sampling.pdf) and [*Common words along determinantal processes with unequal sampling*](../common-words.pdf). Their files stay in place.

## What Lean proves

| Paper | Declaration | Scope |
| --- | --- | --- |
| Theorem 1: existence, one limit for all Følner sequences, uniform convergence, the bound near order one, the dimensions | `Entropy.Symbol.entropy_rate_uniform`, `rates_and_dimension`; restated with Mathlib's definitions as `aligned`, `aligned_dimension` | complete |
| Theorem 6, the counterexample on two sites | `FLQ.counterexample` in [`Pair.lean`](lean/Pair.lean) | complete |

**Written proofs, not in Lean:** all other results.

A separate AI session of the same model family read the whole paper and tested its steps with programs of its own. There was no human review, and we make no claim of priority. The review also rebuilt the Lean files and compared the statement of Theorem 1 with the text.

## Reproduce

With Lean 4.37.1 and network access for Mathlib, `lean/check.sh` rebuilds both proofs and fails unless all six axiom reports show only `propext`, `Classical.choice` and `Quot.sound`. To typeset the paper, run `pdflatex word-probabilities.tex` three times in this folder.

AI systems developed the arguments, formal proofs and text under Sinity's direction. Text is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and code under Apache 2.0.
