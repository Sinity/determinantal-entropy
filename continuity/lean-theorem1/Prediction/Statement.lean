-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-! # The statement of Theorem 1 of "When is determinantal prediction continuous?"

`Theorem1` at the end is the claim. It is proved in `Prediction.Theorem` as `Prediction.theorem1`.

The sites are the points of ℤ^d. A configuration is a function ω : ℤ^d → Bool, with `true` for a one.
The torus is (ℝ/ℤ)^d with the uniform probability measure `volume`, and `mFourier k` is the
character t ↦ exp(2πi k·t). -/
noncomputable section
namespace Prediction
open MeasureTheory UnitAddTorus
open scoped ENNReal

/-- The circle ℝ/ℤ carries its Haar probability measure, as in Mathlib's Fourier analysis on
    `UnitAddTorus`. The torus carries the product measure. -/
scoped instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

abbrev Site (d : ℕ) := Fin d → ℤ
abbrev Torus (d : ℕ) := UnitAddTorus (Fin d)

/-- A measurable function on the torus with values in [0,1]. -/
structure Symbol (d : ℕ) where
  f : Torus d → ℝ
  meas : Measurable f
  nonneg : ∀ t, 0 ≤ f t
  le_one : ∀ t, f t ≤ 1

/-- K(i,j) is the Fourier coefficient ∫ f(t) exp(-2πi(i-j)·t) dt. -/
def Symbol.kernel {d : ℕ} (s : Symbol d) (i j : Site d) : ℂ :=
  mFourierCoeff (fun t => (s.f t : ℂ)) (i - j)

/-- μ is a probability measure and all sites of a finite set S are occupied with probability
    det [K(i,j)], i, j ∈ S. -/
structure IsDPP {V : Type} [DecidableEq V] (μ : Measure (V → Bool)) (K : V → V → ℂ) : Prop where
  prob : IsProbabilityMeasure μ
  minors : ∀ S : Finset V,
    (μ.real {ω | ∀ i ∈ S, ω i = true} : ℂ) = (Matrix.of fun i j : S => K i.1 j.1).det

/-- The observation at all sites other than the origin. -/
def others {d : ℕ} (ω : Site d → Bool) : {i : Site d // i ≠ 0} → Bool := fun i => ω i

/-- The bit at the origin as a real function. -/
def bit {d : ℕ} : (Site d → Bool) → ℝ := Set.indicator {ω | ω 0 = true} 1

/-- G is a version of the prediction P(X₀ = 1 | all other sites): a measurable function of the other
    bits that agrees almost surely with the conditional expectation. -/
structure IsVersion {d : ℕ} (μ : Measure (Site d → Bool)) (G : ({i : Site d // i ≠ 0} → Bool) → ℝ) :
    Prop where
  meas : Measurable G
  ae_eq : (fun ω => G (others ω)) =ᵐ[μ] μ[bit | MeasurableSpace.comap others inferInstance]

/-- The trigonometric polynomial with the coefficients c. It is nonzero if and only if c ≠ 0. -/
def trig {d : ℕ} (c : Site d →₀ ℂ) (t : Torus d) : ℂ := c.sum fun k a => a * mFourier k t

/-- |h|²/(f(1-f)) is integrable for some nonzero trigonometric polynomial h. The quotient is taken
    in [0,∞], so it is infinite where f(1-f) = 0 and h ≠ 0. -/
def Integrability {d : ℕ} (s : Symbol d) : Prop :=
  ∃ c : Site d →₀ ℂ, c ≠ 0 ∧
    ∫⁻ t, ENNReal.ofReal (‖trig c t‖ ^ 2) / ENNReal.ofReal (s.f t * (1 - s.f t)) < ∞

/-- **Theorem 1**, almost sure continuity of the prediction from all other sites. Let f be a measurable
    function on the torus with values in [0,1], not almost everywhere 0 and not almost everywhere 1.
    Let μ be the law of the determinantal process with symbol f. Then some version of the prediction is
    continuous at almost every observation if and only if the integrability condition holds, and in
    this case the prediction lies strictly between 0 and 1 almost surely. -/
def Theorem1 : Prop :=
  ∀ (d : ℕ) (s : Symbol d), ¬ s.f =ᵐ[volume] 0 → ¬ s.f =ᵐ[volume] 1 →
    ∀ μ : Measure (Site d → Bool), IsDPP μ s.kernel →
      ((∃ G, IsVersion μ G ∧ ∀ᵐ y ∂(μ.map others), ContinuousAt G y) ↔ Integrability s) ∧
      (Integrability s → ∀ G, IsVersion μ G → ∀ᵐ y ∂(μ.map others), 0 < G y ∧ G y < 1)

end Prediction
