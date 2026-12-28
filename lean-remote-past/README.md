# The prediction width on the line

> The paper that this page belongs to is now part of [*When is determinantal prediction continuous?*](../continuity/). The files here stay as they were. That paper has a complete Lean proof of the theorem, in [`continuity/lean`](../continuity/lean/).

Sinity, 28 December 2026. Lean formalization assisted by OpenAI Codex. Code under Apache-2.0.

This supplement proves the quantitative part of [Theorem 1, §§1–3](https://github.com/Sinity/determinantal-entropy/blob/67a587897994e90adbf293949240847b98e05025/remote-past.tex) and convergence of the mean width, given the prediction properties below. From a prepared Lean 4.37.1 project with Mathlib at 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf, run `lake env bash /path/to/check.sh` with RemotePast.lean beside the script.

## Reading the declarations

Use two copies of `Side`. In A, true means one. In B, true means zero. Forecasts take histories newest first, while `mass` reads future bits in chronological order. P is the ordinary next-bit probability for true. Q k predicts under the law conditioned on the k sites immediately before the block all being true. At depth j these sites translate to −j−k through −j−1 relative to the predicted bit. The exterior stays fixed in block coordinates as j varies. L is the pointwise limit of Q k. It corresponds to the lower prediction in A and one minus the upper prediction in B.

The following inputs are paper mathematics.

* Finite words have positive probability, so P and each Q k lie strictly between zero and one. Forcing decreases the true prediction after every history. Regression for the event on the exterior gives the cross-product comparison in `Side.regression` by Bayes' formula.
* The all-past infimum a is positive, bounds each forced all-true step from below, and is the limit of ordinary all-true predictions. On the two sides it is GM(f) and GM(1−f), respectively. Only the convergence result requires the last limit.
* Fixed-exterior exhaustion gives pointwise convergence to L. Stationarity identifies the recursive averages with expectations on recent words. Thus A.gap j is E[pⱼ−Lⱼ] and B.gap j is E[Uⱼ−pⱼ]. Their sum is nonincreasing by nesting. The formal theorem allows any two trees satisfying this mean condition.

## What Lean proves

`pinsker` differentiates binary relative entropy minus twice the squared gap in the smaller probability. `Side.run` and `Side.likelihood` give the block bound C = log(P(trueⁿ)/aⁿ). The induction in `budget` charges 4dx−2d² at each split with probability gap x. This is at most 2x² for every real d. The remaining budgets of the children subtract their corresponding log likelihood increments. Averaging closes the induction.

For fixed n the total expected gap converges by finite recursion. Taking d equal to its limiting average gives 2nd² ≤ C in `Side.average`. This avoids dividing by any limiting forced probability. For n ≥ 1, `width` bounds the last mean spread by the two averages and hence by the sum of the two square roots in Theorem 1. `Side.log_run` expands the run logarithm. Cesàro convergence in `Side.vanish` and the squeeze in `forgetting` give mean spread tending to zero. `fair` realizes the hypotheses with independent fair bits and `sharp_at_one` checks equality for an empty history.

The file does not construct the determinantal process or prove the regression, spectral, conditional-expectation, almost sure version, zero geometric mean or entropy assertions.

## Reproduce the check

Run these commands here with Elan and Git installed.

```sh
lake update
lake exe cache get
lake env bash check.sh
```

AI agents developed and checked this supplement under Sinity’s direction. No independent human review is claimed.
