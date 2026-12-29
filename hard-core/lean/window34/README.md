# The finite certificate for 34 sites in Lean

These files belong to Section 10 of [*How dense can a finitely dependent hard-core process be?*](../../hard-core.pdf), second row of the last table. There a certificate with 212 words and eight squares excludes the density 723/2000 = 0.3615 at range two.

| Declaration | What it proves |
| --- | --- |
| `Finite28.exclude34` in [`Certificate34.lean`](Certificate34.lean) | In an ordered commutative ring no numbers satisfy the word identities on 34 sites together with the bounds for runs at density 723/2000. The hypotheses are the two bounds `lo` and `hi` and the structure `Cylinders` in [`Kernel.lean`](Kernel.lean) |
| `Finite28.margin34` | The quotient in the table is less than −3·10⁻¹⁵ |

This directory proves the finite statement at 723/2000. The separate [process proof](../process34/) uses the same words and square bases with new weights at 305026/843779. It proves the strict upper bound 0.3615 for the supremum without assuming attainment.

[`Data34.lean`](Data34.lean) contains the numbers of [`square.json`](../../programs/density/square.json). Lean does not read that file. A separate AI session compared the two and expanded all 220 coefficients again with a program of its own. It also rebuilt the files with Lean 4.37.1 and checked the axioms, which are `propext`, `Classical.choice` and `Quot.sound`. There was no human review.

`bash check.sh` compiles everything from empty objects, without Mathlib. It takes about four minutes and 2.1 GB of memory. [`Controls.lean`](Controls.lean) shows that the test fails if one weight is changed.

AI systems wrote the formal proof under Sinity's direction. Code is under Apache 2.0, text under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
