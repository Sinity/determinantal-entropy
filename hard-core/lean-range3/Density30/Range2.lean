import Density30.Attained
import Bounds

/-! # Range two

`Renewal.range_two`, copied from the public repository, bounds the supremum of the densities at
range two. By `isGreatest_M` the supremum is a maximum. -/

open MeasureTheory ProbabilityTheory

namespace Density30

universe u

variable {Ω : Type*} [MeasurableSpace Ω] {X : ℤ → Ω → Bool} {μ : Measure Ω}

/-- The general definition at range two is the one of the renewal paper. -/
theorem hardCore_two_iff : HardCore 2 X μ ↔ Renewal.HardCore X μ :=
  ⟨fun h => ⟨h.probability, h.measurable, h.stationary, h.exclusion,
      fun S T d => h.independent S T fun s hs t ht => by have := d s hs t ht; push_cast; omega⟩,
    fun h => ⟨h.probability, h.measurable, h.stationary, h.exclusion,
      fun S T d => h.independent S T fun s hs t ht => by
        have := d s hs t ht; push_cast at this; omega⟩⟩

theorem densities_two : densities.{u} 2 = Renewal.hardCoreDensities.{u} := by
  ext p
  constructor
  · rintro ⟨Ω, m, X, μ, h, e⟩
    exact ⟨Ω, m, X, μ, hardCore_two_iff.mp h, e⟩
  · rintro ⟨Ω, m, X, μ, h, e⟩
    exact ⟨Ω, m, X, μ, hardCore_two_iff.mpr h, e⟩

/-- Both bounds at range two, with the constant of the upper certificate. -/
theorem M_two : 0.36127578 < M 2 ∧ M 2 < 305026 / 843779 := by
  have h := Renewal.range_two
  rw [← densities_two] at h
  refine ⟨h.1, ?_⟩
  obtain ⟨Ω, m, X, μ, hX, e⟩ := (isGreatest_M.{0} 2).1
  rw [← e]
  exact (hardCore_two_iff.mp hX).density_lt_305026_843779

end Density30
