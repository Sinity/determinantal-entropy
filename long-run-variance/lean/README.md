# The lower bound for long-run variance

[Proposition 2](../variance.pdf) of *The sharp power for long-run variance on the half-integer lattice* and its consequence for bounded sequences. The manuscript dates from 29 December 2026. This formalization followed on 30 December.

For a centred stationary one-dependent sequence with finite second moment and values in ℤ + 1/2, let S be its one-site variance. Write v for the limit of the variance of the first m terms’ sum divided by m.

- [Statement](LongRunVariance/Statement.lean) defines the hypotheses. Stationarity concerns the law of the whole path. Independence applies to any two sets of indices at distance greater than one.
- [Moments](LongRunVariance/Moments.lean) proves that the limit exists in `Admissible.hasRate`. It is S plus twice the adjacent covariance.
- [Lower](LongRunVariance/Lower.lean) uses the Fourier series of squared distance to the half-integers to compare two independent, identically distributed random variables.
- [LowerBound](LongRunVariance/LowerBound.lean) proves `LongRunVariance.lower`, the inequality vS ≥ 1/384. If the absolute values are bounded by B > 0, `LongRunVariance.lower_of_bounded` gives v ≥ 1/(384B²) for every feasible rate.

These files do not prove existence of a minimizing law, the upper bounds or the limiting exponent. The definition `MainStatement` records the full target.

## Checking the proof

From this directory, with Lean 4.37.1 and the Mathlib revision in `lake-manifest.json`, run

```sh
lake exe cache get
lake build LongRunVariance
```

The [root module](LongRunVariance.lean) prints the axiom dependencies. Both results use only `propext`, `Classical.choice` and `Quot.sound`. A separate AI session compared the statements with the paper. No human review is claimed.

Sinity directed the work. Anthropic Claude formalized the lower bound. OpenAI Codex compared the statements, narrowed the imports and prepared this edition. The [paper notes](../README.md) credit the earlier bound of David Ganz.
