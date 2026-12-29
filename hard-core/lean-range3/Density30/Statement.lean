import Density30.Range2
import Density30.Upper3
import Density30.Lower3

/-! # Bounds for the greatest density of a finitely dependent hard-core process

Theorem 1 of *How dense can a finitely dependent hard-core process be?* (label `main`),
question of Holroyd and Liggett. The statement below uses only definitions of Mathlib.

`D k` is the set of the densities `P(X 0 = 1)` of all processes of marks `X i`, `i ∈ ℤ`, that are
stationary, have almost surely no two adjacent marks, and are `k`-dependent: the families of
variables on any two sets of sites at mutual distance greater than `k` are independent. The
number `M k` is its greatest element. So the maximum exists for every `k`. -/

open MeasureTheory ProbabilityTheory

universe u

theorem hard_core_density_bounds :
    let D (k : ℕ) : Set ℝ := {p | ∃ (Ω : Type u) (_ : MeasurableSpace Ω)
      (X : ℤ → Ω → Bool) (μ : Measure Ω),
      IsProbabilityMeasure μ ∧
      (∀ i, Measurable (X i)) ∧
      (∀ t : ℤ, μ.map (fun ω i => X (i + t) ω) = μ.map (fun ω i => X i ω)) ∧
      (∀ i, ∀ᵐ ω ∂μ, ¬ (X i ω = true ∧ X (i + 1) ω = true)) ∧
      (∀ S T : Set ℤ, (∀ s ∈ S, ∀ t ∈ T, (k : ℤ) < |s - t|) →
        IndepFun (fun ω (s : S) => X s ω) (fun ω (t : T) => X t ω) μ) ∧
      μ.real {ω | X 0 ω = true} = p}
    ∃ M : ℕ → ℝ, (∀ k, IsGreatest (D k) (M k)) ∧
      0.36127578 < M 2 ∧ M 2 < 0.3615 ∧ 0.3817 ≤ M 3 ∧ M 3 < 0.4 := by
  intro D
  have e (k : ℕ) : D k = Density30.densities.{u} k := by
    ext p
    constructor
    · rintro ⟨Ω, m, X, μ, h1, h2, h3, h4, h5, hp⟩
      exact ⟨Ω, m, X, μ, ⟨h1, h2, h3, h4, h5⟩, hp⟩
    · rintro ⟨Ω, m, X, μ, h, hp⟩
      exact ⟨Ω, m, X, μ, h.1, h.2, h.3, h.4, h.5, hp⟩
  refine ⟨Density30.M, fun k => e k ▸ Density30.isGreatest_M k, Density30.M_two.1,
    Density30.M_two.2.trans (by norm_num), ?_, ?_⟩
  · exact le_trans (by norm_num) Density30.le_M_three
  · exact Density30.M_three_lt.trans_le (by norm_num)

namespace Density30

/-- The same with the names `densities` and `M` of `Density30.Defs`. The number `M k` is the same
for probability spaces in all universes, and every density from zero to `M k` occurs. -/
theorem main :
    (∀ k, IsGreatest (densities.{u} k) (M k)) ∧ (∀ k, densities.{u} k = Set.Icc 0 (M k)) ∧
      0.36127578 < M 2 ∧ M 2 < 0.3615 ∧ 0.3817 ≤ M 3 ∧ M 3 < 0.4 :=
  ⟨isGreatest_M, densities_eq_Icc, M_two.1, M_two.2.trans (by norm_num),
    le_trans (by norm_num) le_M_three, M_three_lt.trans_le (by norm_num)⟩

end Density30
