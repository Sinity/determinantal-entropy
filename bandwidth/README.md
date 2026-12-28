# How far back must one look? Determinantal processes of finite range

**Sinity · 28 December 2026 · Research preprint**

[Paper (PDF)](bandwidth.pdf) · [LaTeX](bandwidth.tex) · [Programs](programs/) · [Two inequalities in Lean](Proof.md)

In a determinantal process whose kernel vanishes at distances larger than *b*, bits that are more than *b* places apart are independent. Still a bit can depend on the distant past once the bits between are known. How much does one lose by predicting it from the last *w* bits only?

- **One site** (Theorem 1). The largest loss in entropy decays like exp(−Θ(*w*/*b*²)). So a window of order *b*² log(1/*ε*) is needed for every bit to have error *ε*.
- **Averages and blocks** (Theorem 2). The largest average loss over an interval is much smaller, of order *b*²/*w*² for *w* between *b* and *b*². The information that two blocks of any lengths share, given the *w* bits between them, is there of order *b*²/*w*.
- **Range one** (Theorem 4). The exact orders are 4^(−*w*) for the worst site, 4^(−*w*)/(*w* + 1) on average, and 4^(−*w*)/(*w* + 1)³ for stationary processes.

The kernel may be a projection, and no spectral gap is assumed. For *b* ≥ 2 the lower bounds use kernels that are not stationary. The loss of stationary processes of range at least two is open.

This paper replaces [*How bandwidth controls determinantal prediction*](../bandwidth-scale.pdf), [*Finite range forgets exponentially fast*](../banded-history.pdf) and a [working paper](https://sinity.github.io/math/preprints/history/path.pdf) on limited history. Their files stay in place.

## Proof status

**All theorems have written proofs and none is in Lean.** Lean proves two inequalities for comparing two laws, (6) and a weaker form of (11), under the numerical hypotheses stated in [Proof.md](Proof.md). The programs test formulas for small windows, one of them in floating point. No proof depends on them.

A separate AI session of the same model family read the whole paper, tested its steps with programs of its own and compiled the Lean file. There was no human review, and we make no claim of priority.

## Reproduce

From the root of the repository, with Python 3.10 or later and NumPy:

```sh
for f in bandwidth/programs/*.py; do python3 -IB "$f"; done    # one second
```

[Proof.md](Proof.md) says how to check the Lean file. To typeset the paper, run `pdflatex bandwidth.tex` three times in this folder.

AI systems developed the arguments, programs, formal proofs and text under Sinity's direction. Text is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and code under Apache 2.0.
