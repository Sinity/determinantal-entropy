# The range-two upper bound in Lean

For a stationary two-dependent hard-core process on the integers, let the
density be the probability of a point at zero. Let D be the set of all
such densities. [Supremum34.lean](Supremum34.lean) proves

**sup D ≤ 305026/843779 < 723/2000 = 0.3615.**

This proves the range-two upper bound in Theorem 1 of the [paper](../../hard-core.pdf).
Every individual density is strictly below 305026/843779. At that smaller
threshold the supremum comparison is non-strict. The proof needs no
maximizing process. The [joint proof](../bounds/) also realizes a law at
361275780001/10¹². Attainment of the supremum and both range-three bounds
retain their written proofs.

## Replay

From the repository root with Bash, Python 3.10 or later (standard library)
and Lean 4.37.1 with Lake, run

```sh
bash hard-core/lean/process34/check.sh
```

The script uses the [renewal manifest](../renewal/lake-manifest.json)
(Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`). Lake builds
`Mathlib.Probability.IdentDistrib` and `Mathlib.Data.Nat.Nth` and their
dependencies. Initial setup requires network access. To use an existing
matching Mathlib build, set `PROCESS34_MATHLIB_PATH` to the absolute
search path printed by `lake env printenv LEAN_PATH` in that project.
The proof itself rebuilds in a fresh directory. Pass a new directory
as the sole argument to keep the generated sources, objects and
`check.log` for inspection. Allow about four minutes after Mathlib setup.

The final import [CheckProcess.lean](CheckProcess.lean) checks the
unbundled process hypotheses, the density set, boundary examples and the
axioms. The main declarations use only `propext`, `Classical.choice`
and `Quot.sound`. The finite computation uses kernel reduction.

## Two certificates at width 34

| Replay | Density | Normalized upper bound in Section 10's test |
| --- | ---: | ---: |
| [Original table](../window34/) | 723/2000 | < −3·10⁻¹⁵ |
| This directory | 305026/843779 | < −7·10⁻²⁰ |

Both use the same 212 words and eight square bases. In [weights.json](weights.json)
the word weights follow the binary strings of [square.json](../../programs/density/square.json)
in increasing lexicographic order. The square weights follow its array order.
The scale of the square sum is 10⁻³². The two builds use separate objects
because `Finite28.p` differs.

To inspect the inputs alone, run
`python3 hard-core/lean/process34/prepare.py NEW_DIRECTORY`.
It reconstructs `lower.json`, uses the [exact verifier](../../programs/density/verify.py)
to compute the bound and supplies intermediate integer coefficients for
the 24 groups of words. It specializes the existing `window34` sources in
the new directory and checks [input hashes](inputs.sha256). Lean proves
the identities for the resulting literals, including the group computations
and the sign of the bound. The JSON conversion and hash comparison are
external checks.

## Proof dependencies

1. [MixedLaw.lean](MixedLaw.lean) derives `Renewal.HardCore.mixedLaw` from
   [HardCore](../renewal/Renewal/Process.lean) without a renewal hypothesis.
   A mask requires points only at its true bits. The following word fixes
   every bit. The singleton inclusion is the density.
2. [Exclusion.lean](Exclusion.lean) connects the word identities and run
   bounds to `Finite28.exclude34`. [Process34.lean](Process34.lean) uses
   the real embedding and [thinning](Boundaries.lean) to rule out every
   density at least 305026/843779.
3. `Renewal.sSup_densities_le` applies this uniform bound to the nonempty
   set of densities. The empty process realizes zero.
   `Renewal.sSup_densities_lt` uses the exact gap 217/1687558000 between
   the thresholds.

AI systems developed the proof, code and text under Sinity's direction.
No human mathematical review is claimed. Code is under Apache 2.0 and
text under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
