# How dense can a finitely dependent hard-core process be?

**Sinity · 28 December 2026 · Research preprint**

[Paper (PDF)](hard-core.pdf) · [LaTeX](hard-core.tex) · [Lean](lean/) · [Programs](programs/)

Mark integers at random, with the same law everywhere, so that no two neighbours are marked and sets of sites more than *k* apart are independent. Let *M*(*k*) be the largest possible density of marks. Holroyd and Liggett asked whether *M*(2) = 1/3.

- **Bounds** (Theorem 1). 0.361275069935 < *M*(2) < 0.3615 and 0.3817 ≤ *M*(3) < 0.4.
- **Independent gaps** (Theorem 2). Among renewal processes with *k* = 2 the maximum is 0.355293425804…. Exactly one law attains it, and in this law gaps of 6 and 7 never occur.
- **Two more classes** (Theorems 3 and 4). For *k* = 2 the maximum is 0.357758… if the alternating runs have a constant ratio, and 0.360423… if the long runs survive after scaling by 2^*n*. In both classes one law attains it.
- **Certificates suffice** (Theorem 5). Linear tests on finite windows exclude every density above *M*(*k*), and finite rational certificates prove densities arbitrarily close to *M*(2). So *M*(2) is a computable number.
- **Given interaction** (Theorems 13 to 15). For renewal processes the paper finds the largest density as a function of the interaction at distance two, and which gap vanishes there.

The exact values of *M*(2) and *M*(3) are open.

This paper replaces [*Density bounds for finitely dependent hard-core processes on the line*](../density/density.pdf) and [*The densest two-dependent hard-core renewal process*](../renewal.pdf). Their files stay in place.

## What Lean proves

| Paper | Declaration | Scope |
| --- | --- | --- |
| Theorem 2, both parts | `theorem_one` in [`Statement.lean`](lean/renewal/Renewal/Statement.lean), `Renewal.densest_renewal`, `densest_of_gaps`, `densest_of_runs`, `unique_maximizer` | complete, from the definition of the process. The files use the number 1 of the earlier paper |
| The criterion for renewal processes in Section 3 | `Renewal.renewal_iff` in [`Criterion.lean`](lean/renewal/Renewal/Criterion.lean) | complete |
| The certificate for 34 sites behind *M*(2) < 0.3615 (Theorem 1) | `Finite28.exclude34` and `Finite28.margin34` in [`window34`](lean/window34/) | the finite contradiction only. The step from processes to it is a written proof |
| Steps for Theorem 3 | [`Density.lean`](lean/Density.lean) | the algebra of the upper bound, and an abstract induction over blocks |

**Written proofs, not in Lean:** all other results. The exact arithmetic of the programs is part of the proofs of Theorems 1, 3, 4 and 10 and Propositions 8 and 12.

A separate AI session of the same model family read the whole paper, tested its steps with programs of its own, and rebuilt the Lean files and all exact checks. Another separate session rebuilt `window34`, which was added on 29 December 2026, and compared its numbers with the certificate. There was no human review, and we make no claim of priority.

## Reproduce

```sh
bash hard-core/programs/check.sh                # about 25 seconds, Python 3.10 or later, no packages
python3 hard-core/programs/renewal/phase.py     # numerical, needs mpmath, no proof depends on it
bash hard-core/lean/check.sh                    # Lean 4.37.1, downloads a built Mathlib, then about a minute
bash hard-core/lean/window34/check.sh           # Lean 4.37.1 without Mathlib, about four minutes and 2.1 GB of memory
```

`programs/lower/synthesize.py` shows how the certificate for *M*(2) was found. It needs NumPy and SciPy and is not part of the proof. To typeset the paper, run `pdflatex hard-core.tex` three times in this folder.

AI systems developed the arguments, programs, formal proofs and text under Sinity's direction. Text is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and code under Apache 2.0.
