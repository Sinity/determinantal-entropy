# Theorem 1 of “When is determinantal prediction continuous?” in Lean

[Paper](../../continuity.pdf) · [TeX](../../continuity.tex) · [Statement](Prediction/Statement.lean) · [Theorem](Prediction/Theorem.lean) · [Check](check.sh)

Sinity, 29 December 2026. AI systems developed the arguments, the formal proof and this text under
Sinity’s direction. No independent human review.

Lean proves Theorem 1 in full. It answers the almost sure part of Lyons and Steif, Question 9.8, for the
prediction from all other sites, in every dimension. The process is constructed, not assumed. No
hypothesis is left open and no theorem of another author is assumed.

```lean
theorem prediction (s : Symbol d) (h0 : ¬ s.f =ᵐ[volume] 0) (h1 : ¬ s.f =ᵐ[volume] 1)
    {μ : Measure (Site d → Bool)} (hμ : IsDPP μ s.kernel) :
    ((∃ G, IsVersion μ G ∧ ∀ᵐ y ∂(μ.map others), ContinuousAt G y) ↔ Integrability s) ∧
    (Integrability s → ∀ G, IsVersion μ G → ∀ᵐ y ∂(μ.map others), 0 < G y ∧ G y < 1)
```

`Prediction/Statement.lean` is one page. It holds all definitions and the claim as the proposition
`Theorem1`. The theorem `theorem1 : Theorem1` proves it.

## The definitions

| In the paper | In Lean |
| --- | --- |
| Λ = ℤ^d | `Site d`, the functions `Fin d → ℤ`, for every d ≥ 0 |
| 𝕋^d with the uniform probability measure | `Torus d`, that is (ℝ/ℤ)^d with `volume`. `volume_eq` shows that this is the product of the Haar probability measures |
| e_k(x) = exp(ik·x) on ℝ/2πℤ | `mFourier k`, that is exp(2πi k·t) on ℝ/ℤ |
| Measurable f: 𝕋^d → [0,1], not a.e. 0 or 1 | `s : Symbol d` with `s.f`, and the hypotheses `h0`, `h1` |
| The process X with P(Xᵢ = 1 for i in F) = det f̂(i − j) | a probability measure `μ` on `Site d → Bool` with `IsDPP μ s.kernel`. A one is `true`. `Symbol.exists_unique` gives exactly one for each f, `Symbol.stationary` shows that it is stationary |
| A version of t = P(X₀ = 1 ∣ all other sites) | `IsVersion μ G`: G is a measurable function on {0,1}^(Λ∖{0}) and G of the other bits equals Mathlib’s conditional expectation almost surely |
| Continuous at almost every point | `∀ᵐ y ∂(μ.map others), ContinuousAt G y` in the product topology |
| Nonzero trigonometric polynomial h | `trig c` with finitely supported coefficients `c ≠ 0`. By `trig_zero_iff` this means that h is not the zero function |
| ∫ \|h\|²/(f(1−f)) < ∞ | `Integrability s`, an integral in [0,∞]. The quotient is ∞ where f(1−f) = 0 and h ≠ 0. A nonzero h vanishes only on a null set, so the condition contains 0 < f < 1 a.e., as in the paper |

## Scope

| In the paper | In Lean | |
| --- | --- | --- |
| Theorem 1 | `theorem1`, `prediction` | complete |
| Theorem 1, only if | `necessity` | complete |
| Theorem 1, if | `sufficiency` | complete |
| Remark after Theorem 1 on kernels of finite range | `finite_range` | complete |
| Lemma 9, the two domains and the integrability condition | `integrability_iff`, `Plus.range` | complete |
| Lemma 8, L(B) ≥ 1/(1+E₊(B)) and U(A) ≤ 1 − 1/(1+E₋(A)) | `Symbol.lower_bound`, `pred_ge`, `pred_le` | the two inequalities used here, not the equalities |
| Lemma 10 | `ae_good`, from `Symbol.box_bounds` and `stationary_zero` | for the partition into zeros and ones of X. The box bounds hold for every partition |
| Lemma 7 | `lo_continuousAt`, `ae_agree` | only what is used here |
| By Lyons and Steif, Corollary 7.14, the condition is the strong full K property | – | not in this project |
| All other results of the paper | – | not in this project |

## The proof

The route is that of the paper. These steps differ or were only cited there.

1. A nonzero trigonometric polynomial is nonzero almost everywhere. The proof restricts it to translates
   of a line in a direction that separates its frequencies, and uses Fubini’s theorem.
2. Fourier uniqueness for integrable functions on the torus is proved from the density of the characters.
3. The lower bound for a finite prediction comes from one vector in L², Bessel’s inequality and the
   Cauchy–Schwarz inequality. No infinite determinant or limit of projections is used.
4. If no nonzero p has ∫ |p|²/f < ∞, finitely many characters lie in the closed span of the others in the
   space with weight f. Long sets of ones then drive every prediction to 0. So every version is at most 0
   at its continuity points, and its mean ∫ f would be 0.
5. The trace estimate needs no sum outside the box. Cutting a space L down to W by m linear conditions
   lowers the sum of the squared projections of any finite orthonormal system by at most m.
6. The defect fields are upper semicontinuous or indicators of closed and open sets, hence measurable.
   Stationarity then makes them vanish almost surely.
7. The version is the supremum of 1/(1+∫ω|p|²) over the polynomials p that the observation admits. It is
   lower semicontinuous, and the upper bound of the complementary process is upper semicontinuous. It is
   continuous wherever they agree.

`Process`, `Cylinder`, `Regression` and `Distance` are the files of the same name in
[`../remote-past`](../remote-past/), which hold for every index set. Only the namespace is changed.
`Symbol` and `Average` follow `Symbol`, `Line` and `Version` there. `rank_bound`, `vanishing`,
`support_transfer`, `reciprocal` and `collapse` come from [`../AlmostEndpoints.lean`](../AlmostEndpoints.lean).

## Reproduce

With Git and Elan installed, run here

```sh
lake exe cache get
lake env bash check.sh
```

The script checks the pins and the checksums, compiles all modules from source in a new directory,
compares the definitions, the statements and the axiom reports with `audit.txt`, and checks the modules
again with `leanchecker`. Every report lists exactly `propext`, `Classical.choice` and `Quot.sound`.
`lake build` works as well. Lean 4.37.1, Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`.

Text CC BY 4.0. Code Apache 2.0.
