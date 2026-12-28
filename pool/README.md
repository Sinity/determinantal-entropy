# One discrete draw for a continuous determinantal process

Sinity · 28 December 2026 · [Paper](pool.pdf) · [LaTeX source](pool.tex)

Draw independent locations from the reference distribution, then make one discrete determinantal draw. For a positive self-adjoint trace-class contraction with its spectral Gram diagonal on an atomless standard probability space, the output law averaged over the locations converges in total variation. This addresses [MathOverflow 451077](https://mathoverflow.net/questions/451077).

| Inputs | Rule | Guarantee |
|---|---|---|
| Sampled correlation matrix | Clip eigenvalues above one after dividing by the pool size m | Convergence. Even a bounded projection can have error of order 1/√m. |
| Same | Estimate the number of unit eigenvalues using five subpools, correct the leading eigenvalues and clip the rest | Error O(1/m) for a square-integrable diagonal, sharp for this rule. The constant may depend on the kernel. |
| Resolvent on the nonmandatory space and unit eigenvectors | Project onto the sampled mandatory space and compress the resolvent | Explicit bound (4) and convergence even without the second moment. |

The pool is resampled on each trial. The statements assume exact arithmetic. The paper includes the tie and rank-deficiency conventions. Build with three passes of pdflatex pool.tex in TeX Live 2025.

AI systems developed and checked the arguments and prepared the text under Sinity's direction. Written proofs, no Lean verification, human peer review or priority claim. CC BY 4.0.
