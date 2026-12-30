import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Long-run variance on the half-integer lattice: definitions and statement

Source: `long-run-variance/variance.tex`, theorem `main`, in the public branch
`public/determinantal-entropy` at commit 4694fc0240ae53c81e04f4023f42fbf6033786d6.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace LongRunVariance

/-- `X` is a centred stationary one-dependent sequence with values in `ℤ + 1/2` and
finite second moment. One-dependence: the restrictions of the sequence to two sets of
indices at distance greater than one are independent. -/
structure Admissible {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : ℤ → Ω → ℝ) :
    Prop where
  measurable : ∀ i, Measurable (X i)
  halfInteger : ∀ i, ∀ᵐ ω ∂μ, ∃ k : ℤ, X i ω = k + 1 / 2
  memLp : ∀ i, MemLp (X i) 2 μ
  centred : ∀ i, ∫ ω, X i ω ∂μ = 0
  stationary : ∀ k : ℤ, μ.map (fun ω i => X (i + k) ω) = μ.map (fun ω i => X i ω)
  oneDependent : ∀ s t : Set ℤ, (∀ i ∈ s, ∀ j ∈ t, 1 < |i - j|) →
    IndepFun (fun ω (i : s) => X i ω) (fun ω (j : t) => X j ω) μ

/-- `v` is the long-run variance `lim Var(X₁ + … + X_m) / m`. -/
def HasRate {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : ℤ → Ω → ℝ) (v : ℝ) : Prop :=
  Tendsto (fun m : ℕ => Var[fun ω => ∑ j ∈ Finset.Icc (1 : ℤ) m, X j ω; μ] / m) atTop (𝓝 v)

/-- The law `μ` on `ℤ → ℝ` is invariant under simultaneous sign reversal. -/
def SignSymmetric (μ : Measure (ℤ → ℝ)) : Prop := μ.map (fun x i => -x i) = μ

/-- `v` is the long-run variance of an admissible sequence with `|X₀| ≤ B`. Sequences are
represented by their laws on `ℤ → ℝ`. -/
def rates (B : ℝ) : Set ℝ :=
  {v | ∃ μ : Measure (ℤ → ℝ), IsProbabilityMeasure μ ∧ Admissible μ (fun i x => x i) ∧
    (∀ᵐ x ∂μ, |x 0| ≤ B) ∧ HasRate μ (fun i x => x i) v}

/-- The least long-run variance `m(B)`. That the infimum is attained is part of the theorem. -/
noncomputable def m (B : ℝ) : ℝ := sInf (rates B)

/-- The proposition of Section 2: `V · S ≥ 1/384` for every admissible sequence. -/
def LowerStatement : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℤ → Ω → ℝ),
    Admissible μ X → ∀ v, HasRate μ X v → 1 / 384 ≤ v * Var[X 0; μ]

/-- The theorem `main` of the paper. -/
def MainStatement : Prop :=
  (∃ C B₀ : ℝ, 0 < B₀ ∧ ∀ B ≥ B₀,
    IsLeast (rates B) (m B) ∧
    1 / (384 * B ^ 2) ≤ m B ∧ m B ≤ C * (Real.log B) ^ 4 / B ^ 2 ∧
    ∃ μ : Measure (ℤ → ℝ), IsProbabilityMeasure μ ∧ Admissible μ (fun i x => x i) ∧
      SignSymmetric μ ∧ (∀ᵐ x ∂μ, |x 0| ≤ B) ∧
      ∃ v, HasRate μ (fun i x => x i) v ∧ v ≤ C * (Real.log B) ^ 4 / B ^ 2) ∧
  Tendsto (fun B => Real.log (m B) / Real.log B) atTop (𝓝 (-2)) ∧
  (∃ C V₀ : ℝ, 0 < V₀ ∧ ∀ V ≥ V₀,
    ∃ μ : Measure (ℤ → ℝ), IsProbabilityMeasure μ ∧ Admissible μ (fun i x => x i) ∧
      SignSymmetric μ ∧ (∃ B : ℝ, ∀ᵐ x ∂μ, |x 0| ≤ B) ∧
      Var[fun x : ℤ → ℝ => x 0; μ] ≤ V ∧
      ∃ v, HasRate μ (fun i x => x i) v ∧ v ≤ C * (Real.log V) ^ 3 / V)

end LongRunVariance
