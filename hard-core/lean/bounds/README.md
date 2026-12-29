# Both density bounds at range two

[Bounds.lean](Bounds.lean) proves the range-two part of Theorem 1 of
[the paper](../../hard-core.pdf). Let *M*(2) be the supremum of the
densities of stationary two-dependent hard-core processes on the integers.

* `Renewal.range_two` proves **0.36127578 < *M*(2) ≤ 305026/843779 < 0.3615**.
* `HardCoreTransfer.DirectLift.realization` gives one probability law on
  ℤ → Bool of density **361275780001/10¹²**. Its probabilities agree with
  the explicit model for every finite mask at every integer offset.

[HardCore](../renewal/Renewal/Process.lean) requires measurable coordinates,
stationarity under all translations, almost sure exclusion of adjacent points
and independence on any two sets at mutual distance at least three. Density
means the probability of a point at zero. The [supremum](../process34/Supremum34.lean)
ranges over all such processes on probability spaces in Lean's `Type`.
There is no renewal hypothesis. Compactness and existence of a maximizer,
the Hankel rank calculation and the bounds at range three have written proofs.

## Replay

From the repository root with Bash, Python 3.10 or later (standard library),
Lean 4.37.1 and Lake, run

```sh
bash hard-core/lean/bounds/check.sh
```

The [renewal manifest](../renewal/lake-manifest.json) pins Mathlib at
`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. Lake builds
`Mathlib.Probability.IdentDistrib`, `Mathlib.Data.Nat.Nth` and
`Mathlib.MeasureTheory.Constructions.KolmogorovExtension` with their
dependencies. Initial setup requires network access. For an existing
matching build, set `PROCESS34_MATHLIB_PATH` to the absolute search path
from `lake env printenv LEAN_PATH` in that Mathlib project.

Pass a new directory as the sole argument to retain the generated sources,
objects and logs. Allow about seven minutes after Mathlib setup. The script
runs the [upper proof](../process34/) once in `upper/`, then builds the
lower proof and joint import in `lower/`. [CheckBounds.lean](CheckBounds.lean)
checks both endpoints and prints the statements and axioms. The two
theorems use only `propext`, `Classical.choice` and `Quot.sound`.

## From the data to a law

1. [generate.py](generate.py) reads the same [witness](../../programs/lower/pair/witness.json)
   as the [exact checker](../../programs/lower/pair/check.py) of Section 7.
   With scale 10¹² the input gives the numerator, the scaled matrix, four
   scaled weights and 285 rays. The weights sum to one after rescaling.
   Append the all-ones vector as the last ray. Each frame joins this vector
   with four indexed rays. The runs select frames for gaps 2 through 30,
   in generator order within each gap.
2. The generator expands eight [hashed Lean files](generated.sha256) in the
   build directory. Lean checks the integer identities for the powers, the
   recurrence and 29 × 286 cone inclusions. The JSON conversion, digest
   comparison and the independent Python determinant check are external.
3. [DirectLift.lean](DirectLift.lean) proves positivity for all gaps and
   the [window identities](WindowLawDefs.lean). A mask uses `none` for a free
   site and `some b` for a prescribed bit. [WindowLaw.lean](WindowLaw.lean)
   constructs consistent finite measures and extends them to a law on the
   whole line. Its independence proof allows interleaved sets.
4. The realized density exceeds 0.36127578 by 10⁻¹². The upper proof
   excludes every density at least 305026/843779 using a second set of
   weights for the 34-site test. The supremum comparison there is non-strict.
   The [original certificate](../window34/) at 723/2000 retains its own replay.

AI systems developed the proof, code and text under Sinity's direction.
No human mathematical review is claimed. Code is under Apache 2.0 and
text under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
