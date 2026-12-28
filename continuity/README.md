# When is determinantal prediction continuous?

**Sinity · 28 December 2026 · Research preprint**

[Paper (PDF)](continuity.pdf) · [LaTeX](continuity.tex) · [Lean](lean/) · [Programs](programs/)

A measurable function *f* with values between 0 and 1 on a torus defines a stationary determinantal process of bits. Hide one bit and observe others. Does the prediction depend continuously on what is observed? [Lyons and Steif](https://rdlyons.pages.iu.edu/pdf/dyn.pdf#page=54) asked this in Question 9.8.

- **All other bits, almost surely** (Theorem 1). In every dimension the prediction is continuous at almost every observation exactly when |*h*|²/(*f*(1 − *f*)) is integrable for some nonzero trigonometric polynomial *h*.
- **The past on the line, almost surely** (Theorem 2). The condition is that *f* and 1 − *f* have positive geometric means. In this case simple lower bounds for the entropy converge, with an explicit error.
- **Every observation** (Theorems 3 and 4). Two tests are necessary and sufficient when all other bits are observed. They show that isolated contacts of *f* with 0 and 1, of any power order, do no harm.
- **Finite range on the line** (Theorem 6). The influence of distant bits falls exponentially on average, but in the worst case it can fall as slowly as 1/*n*.
- **The plane** (Proposition 13 and Theorems 17 to 19). A kernel of range two can have a discontinuity that no version removes. For ordered lattices the paper computes what remains of a forced distant past.

A criterion for continuity at every past is open, even on the line.

This paper replaces the [earlier edition](../odds.pdf) with the same title, [*Finite-range determinantal processes on the line are quasi-local*](../quasilocality.pdf) and [*The remote past of a stationary determinantal process*](../remote-past.pdf). Their files stay in place.

## What Lean proves

| Paper | Declaration | Scope |
| --- | --- | --- |
| Theorem 2, for every measurable *f* except 0 and 1 almost everywhere | `Past.remote_past` in [`lean/remote-past`](lean/remote-past/) | complete, with the process, the bound (2) and the convergence of the entropy bounds |
| Steps for Theorem 1 | [`AlmostEndpoints.lean`](lean/AlmostEndpoints.lean) | under explicit hypotheses |
| Lemma 20, second bound | `TiltPast.endpoint` in [`Endpoint.lean`](lean/Endpoint.lean) | for finite rational arrays |

**Written proofs, not in Lean:** all other results. The programs check finite windows in exact arithmetic and prove no limit.

A separate AI session of the same model family read the whole paper, tested its steps with programs of its own and rebuilt the Lean files. There was no human review, and we make no claim of priority.

## Reproduce

```sh
bash continuity/programs/check.sh    # two seconds, Python 3.9 or later, no packages
bash continuity/lean/check.sh        # Lean 4.37.1, downloads a built Mathlib, then a few minutes
```

To typeset the paper, run `pdflatex continuity.tex` three times in this folder.

AI systems developed the arguments, programs, formal proofs and text under Sinity's direction. Text is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and code under Apache 2.0.
