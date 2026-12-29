import Mathlib.Probability.Independence.Basic

/-! # Stationary `k`-dependent hard-core processes on the integers

The definitions of Section 1 of *How dense can a finitely dependent hard-core process be?*,
for every range `k`. A process of marks is given by its indicators `X i : Ω → Bool`. -/

open MeasureTheory ProbabilityTheory

namespace Density30

universe u

/-- A stationary `k`-dependent process of marks on the integers without two adjacent marks. -/
structure HardCore {Ω : Type*} [MeasurableSpace Ω] (k : ℕ) (X : ℤ → Ω → Bool) (μ : Measure Ω) :
    Prop where
  probability : IsProbabilityMeasure μ
  measurable : ∀ i, Measurable (X i)
  /-- All translates have the same law. -/
  stationary : ∀ t : ℤ, μ.map (fun ω i => X (i + t) ω) = μ.map (fun ω i => X i ω)
  /-- Almost surely no two adjacent sites are marked. -/
  exclusion : ∀ i, ∀ᵐ ω ∂μ, ¬ (X i ω = true ∧ X (i + 1) ω = true)
  /-- The families on any two sets of sites at mutual distance greater than `k` are independent. -/
  independent : ∀ S T : Set ℤ, (∀ s ∈ S, ∀ t ∈ T, (k : ℤ) < |s - t|) →
    IndepFun (fun ω (s : S) => X s ω) (fun ω (t : T) => X t ω) μ

/-- All densities `P(X 0 = 1)` of stationary `k`-dependent hard-core processes,
on arbitrary probability spaces. -/
def densities (k : ℕ) : Set ℝ :=
  {p | ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (X : ℤ → Ω → Bool) (μ : Measure Ω),
    HardCore k X μ ∧ μ.real {ω | X 0 ω = true} = p}

/-- The number `M(k)`. By `isGreatest_M` it is the greatest density at range `k`. -/
noncomputable def M (k : ℕ) : ℝ := sSup (densities.{0} k)

end Density30
