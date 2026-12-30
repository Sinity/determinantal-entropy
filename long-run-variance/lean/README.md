# Long-run variance on the half-integer lattice

[Theorem 1 and Proposition 2](../variance.pdf) of *The sharp power for long-run variance on the half-integer lattice*. The manuscript dates from 29 December 2026. This formalization followed on 30 December.

For a centred stationary one-dependent sequence with finite second moment and values in ℤ + 1/2, let S be its one-site variance. Write v for the limit of the variance of the first m terms’ sum divided by m.

- [Statement](LongRunVariance/Statement.lean) defines the hypotheses. Stationarity concerns the law of the whole path. Independence applies to any two sets of indices at distance greater than one.
- [Moments](LongRunVariance/Moments.lean) proves that the limit exists in `Admissible.hasRate`. It is S plus twice the adjacent covariance.
- [Lower](LongRunVariance/Lower.lean) uses the Fourier series of squared distance to the half-integers to compare two independent, identically distributed random variables.
- [LowerBound](LongRunVariance/LowerBound.lean) proves `LongRunVariance.lower`, the inequality vS ≥ 1/384. If the absolute values are bounded by B > 0, `LongRunVariance.lower_of_bounded` gives v ≥ 1/(384B²) for every feasible rate.

[VarianceMain](LongRunVariance/VarianceMain.lean) proves `LongRunVariance.Symbol.variance_main`, the full `MainStatement` in [Statement](LongRunVariance/Statement.lean). For all sufficiently large real B the minimum is attained, lies between 1/(384B²) and C log⁴(B)/B², and has logarithmic slope tending to −2. A sign-symmetric law witnesses the upper bound. It need not minimize the rate. For all sufficiently large real V a separate bounded sign-symmetric law has variance at most V and rate at most C log³(V)/V.

## Checking the proof

From this directory, with Lean 4.37.1 and the Mathlib revision in `lake-manifest.json`, run

```sh
lake exe cache get
lake build LongRunVariance
```

Lake fetches [Campaign v1.0.0](https://github.com/Sinity/lean-campaign/tree/4fe2050bd9913b259b02b8d1ae2651702e8300f1) at a fixed commit. The periodic integral and Fourier decay arguments use its Strip and Fourier modules. The [first formal edition](https://github.com/Sinity/determinantal-entropy/tree/f5e36a1eba70f3342f01fa817852efcee137fef7/long-run-variance/lean) includes the earlier local proofs. The theorem statements and manuscript are unchanged.

The author build checked the main module with Lean and the pinned dependencies. The [axiom reports](axioms.txt) list only `propext`, `Classical.choice` and `Quot.sound`. An independent AI session compared the statement with Theorem 1. This covers attainment for sufficiently large B. The discussion of smaller budgets and historical claims are outside the comparison.

Sinity directed the work. Anthropic Claude formalized the lower bound. OpenAI Codex formalized the construction, attainment and remaining conclusions and prepared this edition. The [paper notes](../README.md) credit the earlier bound of David Ganz.
