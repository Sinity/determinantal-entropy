# One discrete draw for a continuous determinantal process

**Sinity · Second edition, 28 December 2026 · Research preprint**

[Paper (PDF)](pool.pdf) · [LaTeX](pool.tex) · [Lean](lean/) · [Programs](programs/) · [First edition (PDF)](https://github.com/Sinity/determinantal-entropy/blob/beaae9a311db39e06457fbcba452c1a7b4f3f799/pool/pool.pdf)

Draw *m* independent locations from the reference distribution, then make one discrete determinantal draw from this pool. Does the result approximate the continuous determinantal process? [MathOverflow 451077](https://mathoverflow.net/questions/451077) asked this. [ckpxgfnksd-max](https://github.com/lefttosolve2/open-math-agents/issues/236227#issuecomment-7546889605) answered it first, on 9 December 2026, for the resolvent rule and kernels of norm less than one, with an error *O*(1/*m*) for bounded diagonals. The law of the output, averaged over the pool, converges in total variation for three rules:

| What is known | Rule | Guarantee |
|---|---|---|
| Sampled correlation matrix | Clip the eigenvalues above one after dividing by *m* | Convergence. Even a bounded projection can have an error of order 1/√*m* |
| The same | Estimate the number of unit eigenvalues from five subpools, set the leading eigenvalues to one and clip the rest | Error *O*(1/*m*) if the diagonal of the kernel is square integrable. The order is sharp. The constant may depend on the kernel |
| Resolvent and the eigenvectors with eigenvalue one | Project onto the sampled eigenspace and compress the resolvent | Convergence without the second moment, and an explicit bound of order 1/*m* with it. The order is sharp |

The pool is drawn again in every trial. The statements assume exact arithmetic. The kernel is a positive self-adjoint trace-class contraction on an atomless standard probability space, with its spectral diagonal.

The second edition has the third rule in its main theorem and a full proof for it. The third edition only adds the credit for the earlier answer. The main results are the same.

## What is verified

**Written proofs, not in Lean:** Theorem 1 and Proposition 2. [Lean](lean/) proves the counting and averaging steps behind the explicit bound in Theorem 1(c) for finite tables of natural numbers. Nothing in Lean concerns the kernel, integrals, limits or total variation. [`pool_check.py`](programs/pool_check.py) checks small cases in exact fractions.

A separate AI session of the same model family read the whole paper and rebuilt the Lean file. There was no human review, and we make no claim of priority.

## Reproduce

```sh
bash pool/programs/check.sh    # Python 3.9 or later, no packages, a few seconds
bash pool/lean/check.sh        # Lean 4.37.1 without Mathlib, two seconds
```

To typeset the paper, run `pdflatex pool.tex` three times in this folder.

AI systems developed the arguments, programs, formal proofs and text under Sinity's direction. Text is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and code under Apache 2.0.
