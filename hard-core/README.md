# How dense can a finitely dependent hard-core process be?

**Sinity · Version 2 · 29 December 2026 · Research preprint**

[Paper (PDF)](hard-core.pdf) · [LaTeX](hard-core.tex) · [Lean](lean/) · [Programs](programs/)

Mark integers at random, with the same law everywhere, so that no two neighbours are marked and sets of sites more than *k* apart are independent. Let *M*(*k*) be the largest possible density of marks. Holroyd and Liggett asked whether *M*(2) = 1/3.

- **Bounds** (Theorem 1). 0.36127578 < *M*(2) < 0.3615 and 0.3817 ≤ *M*(3) < 0.4.
- **Independent gaps** (Theorem 2). Among renewal processes with *k* = 2 the maximum is 0.355293425804…. Exactly one law attains it, and in this law gaps of 6 and 7 never occur.
- **Two more classes** (Theorems 3 and 4). For *k* = 2 the maximum is 0.357758… if the alternating runs have a constant ratio, and 0.360423… if the long runs survive after scaling by 2^*n*. In both classes one law attains it.
- **Certificates suffice** (Theorem 5). Linear tests on finite windows exclude every density above *M*(*k*), and finite rational certificates prove densities arbitrarily close to *M*(2). So *M*(2) is a computable number.
- **Given interaction** (Theorems 13 to 15). For renewal processes the paper finds the largest density as a function of the interaction at distance two, and which gap vanishes there.

At range two, Section 7 constructs a law of rank five with density exactly 0.361275780001. A pair of complex conjugate eigenvalues occurs in its real transfer matrix. The proof checks 29 return maps and uses a recurrence of order 30 for the rest. The rank-four example from the [first edition](https://github.com/Sinity/determinantal-entropy/blob/a3cc05594a41777d23addc871d5d94143cee4c78/hard-core/hard-core.pdf) remains in Section 7.

The exact values of *M*(2) and *M*(3) are open.

This paper replaces [*Density bounds for finitely dependent hard-core processes on the line*](../density/density.pdf) and [*The densest two-dependent hard-core renewal process*](../renewal.pdf). Their files stay in place.

## What Lean proves

| Paper | Declaration | Scope |
| --- | --- | --- |
| Theorem 2, both parts | `theorem_one` in [`Statement.lean`](lean/renewal/Renewal/Statement.lean), `Renewal.densest_renewal`, `densest_of_gaps`, `densest_of_runs`, `unique_maximizer` | complete, from the definition of the process. The files use the number 1 of the earlier paper |
| The criterion for renewal processes in Section 3 | `Renewal.renewal_iff` in [`Criterion.lean`](lean/renewal/Renewal/Criterion.lean) | complete |
| Theorem 1, both bounds at range two | [`Renewal.range_two`](lean/bounds/Bounds.lean) | For the supremum over all stationary two-dependent hard-core processes, 0.36127578 < *M*(2) ≤ 305026/843779 < 0.3615. |
| Section 7, lower bound | [`HardCoreTransfer.DirectLift.realization`](lean/bounds/) | A law on the two-sided sequence space realizes all the finite window probabilities of the model and has density 361275780001/10¹². |
| Section 10, upper bound with new weights | `Renewal.sSup_densities_le` and `Renewal.sSup_densities_lt` in [`process34`](lean/process34/) | From the process definition, the supremum is at most 305026/843779 < 0.3615. The proof uses a second set of weights. |
| Section 10, original 34-site certificate | `Finite28.exclude34` and `Finite28.margin34` in [`window34`](lean/window34/) | Finite contradiction at 723/2000 with the weights in the table. |
| Steps for Theorem 3 | [`Density.lean`](lean/Density.lean) | the algebra of the upper bound, and an abstract induction over blocks |

The rank calculation in Section 7, both bounds at range three and existence of a maximizing process in the full class have written proofs. The [pair checker](programs/lower/pair/check.py) verifies the determinant used for the rank. The exact arithmetic of the programs is part of the proofs of Theorems 1, 3, 4 and 10 and Propositions 8 and 12.

A separate AI session of the same model family read the first edition, tested its steps with programs of its own, and rebuilt the original Lean files and exact checks. Another separate session rebuilt `window34`, which was added on 29 December 2026, and compared its numbers with the certificate. For this revision a separate AI session checked the lower bound, reconstructing the return maps by gap convolution and the recurrence from the polynomial in Section 7. There was no human review, and we make no claim of priority.

## Reproduce

For the exact arithmetic of Section 7 alone, run `python3 -I -B hard-core/programs/lower/pair/check.py` from the repository root with Python 3.10 or later. It reads [witness.json](programs/lower/pair/witness.json) alongside the [checker](programs/lower/pair/check.py). The file gives the scaled numerator, matrix and first four weights, with the last fixed by the sum. Each frame lists four zero-based ray indices. Prepend the all-ones vector to form the basis. Runs give a count and a frame index, in gap order from 2 to 30 and then generator order with the all-ones vector last. The full replay includes this check.

```sh
bash hard-core/programs/check.sh                # about 25 seconds, Python 3.10 or later, no packages
python3 hard-core/programs/renewal/phase.py     # numerical, needs mpmath, no proof depends on it
bash hard-core/lean/check.sh                    # Lean 4.37.1, downloads a built Mathlib, then about a minute
bash hard-core/lean/bounds/check.sh             # both range-two bounds, includes process34, Python 3.10 or later
bash hard-core/lean/window34/check.sh           # Lean 4.37.1 without Mathlib, about four minutes and 2.1 GB of memory
```

See the [joint replay](lean/bounds/) for the Mathlib pin and generated data. The [upper proof](lean/process34/) can also be run alone with `bash hard-core/lean/process34/check.sh`.

`programs/lower/synthesize.py` shows how the rank-four example was found. It needs NumPy and SciPy and is not part of the proof. To typeset the paper, run `pdflatex hard-core.tex` three times in this folder.

AI systems developed the arguments, programs, formal proofs and text under Sinity's direction. Text is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and code under Apache 2.0.
