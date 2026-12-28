# Cut ranks and determinantal prediction

**Sinity · 28 December 2026 · Research preprint**

[Paper (PDF)](cut-ranks.pdf) · [LaTeX](cut-ranks.tex) · [Programs](programs/)

Hide one site of a finite window in a determinantal process and predict its bit from all the others. How much of the prediction can depend on the exterior of the window?

- **All cuts** (Theorem 1). Suppose that each point is kept with a given probability below one inside the window, and that the rank of the kernel is given across every cut of the window. The paper finds the exact supremum of the summed mean prediction ranges. It is the expected maximum weight of an independent set in a matroid, among sites chosen by independent coins.
- **One cut** (Corollary 2). If only the rank *r* of the window with *n* sites is known and the kernel is at most *ρI* with *ρ* < 1, the supremum is *ρ*/(1 − *ρ*) · **E** min(*r*, Bin(*n*, 1 − *ρ*)).
- **Every word** (Theorem 3). A similar bound holds on every single word, without an average.
- **Projections** (Theorem 4). For thinned projections the answer can be smaller. At cut rank one it is computed from the longest circuits and cocircuits through an extra element of a matroid.
- **Beyond kernels** (Theorems 13 and 15). Random samples of fixed size with the Rayleigh property satisfy the same bound. For lattice processes of finite range there is an explicit rate of decay in every dimension.

Projections with a cut of rank two or more are open.

This paper replaces [*A sharp cut-rank bound for determinantal prediction*](../separators.pdf), [*Determinantal prediction with prescribed cut ranks*](../cut-profile.pdf) and [*Circuits and prediction for determinantal projections*](../port-circuits.pdf). Their files stay in place.

## Proof status

**All results have written proofs. Nothing is in Lean.** The programs check finite cases in exact rational arithmetic and prove no general statement.

A separate AI session of the same model family read the whole paper and tested its steps with programs of its own. There was no human review, and we make no claim of priority.

## Reproduce

From the root of the repository, with Python 3.10 or later and no packages:

```sh
for f in cut-ranks/programs/*.py; do python3 -IB "$f"; done
```

This takes a few seconds. To typeset the paper, run `pdflatex cut-ranks.tex` three times in this folder.

AI systems developed the arguments, programs and text under Sinity's direction. Text is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and code under Apache 2.0.
