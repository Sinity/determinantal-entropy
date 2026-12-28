import Renewal.Definition
import Renewal.Theorem

/-! # Theorem 1 in Mathlib terms only

For comparison with the paper. A random subset of the integers is given by its law on `ℤ → Bool`.
The only definition needed is `RenewalLaw`, which uses nothing from the other files. -/

open MeasureTheory ProbabilityTheory

/-- `ν` is the law of a stationary, hard-core, two-dependent subset of the integers of positive density.
Conditional on a point at zero, its points to the right of zero are `g 0, g 0 + g 1, …` for independent
positive integers `g j` with common law `F`. -/
def RenewalLaw (ν : Measure (ℤ → Bool)) (F : Measure ℕ) : Prop :=
  IsProbabilityMeasure ν ∧
  (∀ k : ℤ, ν.map (fun x i => x (i + k)) = ν) ∧
  (∀ i : ℤ, ν {x | x i = true ∧ x (i + 1) = true} = 0) ∧
  (∀ S T : Set ℤ, (∀ s ∈ S, ∀ t ∈ T, 3 ≤ |s - t|) →
    IndepFun (fun (x : ℤ → Bool) (s : S) => x s) (fun (x : ℤ → Bool) (t : T) => x t) ν) ∧
  ν {x | x 0 = true} ≠ 0 ∧ IsProbabilityMeasure F ∧ F {0} = 0 ∧
  ∀ B : Set (ℕ → Bool), MeasurableSet B →
    ν[{x | (fun n : ℕ => x n) ∈ B} | {x | x 0 = true}] =
      Measure.infinitePi (fun _ : ℕ => F)
        {g | (fun n => open Classical in decide (∃ m, ∑ j ∈ Finset.range m, g j = n)) ∈ B}

namespace Renewal

lemma renewalLaw_iff {ν : Measure (ℤ → Bool)} {F : Measure ℕ} :
    RenewalLaw ν F ↔ IsRenewal coord ν ∧ (palm coord ν).map (spacing coord 0) = F := by
  have ident : (fun (x : ℤ → Bool) i => coord i x) = id := rfl
  have mr : Measurable (right coord) := Measurable.of_eval fun n => measurable_pi_apply (n : ℤ)
  constructor
  · rintro ⟨pν, stat, excl, ind, pos, pF, zero, law⟩
    have h : HardCore coord ν :=
      { probability := pν
        measurable := fun i => measurable_pi_apply i
        stationary := fun k => by rw [ident, Measure.map_id]; exact stat k
        exclusion := fun i => measure_eq_zero_iff_ae_notMem.mp (excl i)
        independent := ind }
    refine h.isRenewal_of_points ?_ F zero (Measure.ext fun B hB => ?_)
    · exact ENNReal.toReal_pos pos (measure_ne_top _ _)
    · rw [Measure.map_apply mr hB, Measure.map_apply measurable_points hB]
      exact law B hB
  · rintro ⟨h, rfl⟩
    have := h.palm_probability h.positive
    refine ⟨h.probability, fun k => ?_, fun i => measure_eq_zero_iff_ae_notMem.mpr (h.exclusion i),
      h.independent, fun z => ?_, ?_, h.points.1, fun B hB => ?_⟩
    · have := h.stationary k
      rwa [ident, Measure.map_id] at this
    · have := h.positive
      rw [density, Measure.real] at this
      exact this.ne' (by rw [show {x : ℤ → Bool | coord 0 x = true} = {x | x 0 = true} from rfl, z]; rfl)
    · exact (Measure.isProbabilityMeasure_map_iff
        (measurable_spacing h.measurable 0).aemeasurable).mpr inferInstance
    · have := congrArg (fun κ : Measure (ℕ → Bool) => κ B) h.points.2
      simp only [Measure.map_apply mr hB, Measure.map_apply measurable_points hB] at this
      exact this

end Renewal

open Renewal in
/-- **Theorem 1.** Among all renewal laws the greatest density is `(1 - 2α + 3α²)/2 = 0.355293425804…`,
where `α` is the only zero of `1 - 4a + 4a² + 4a³ - 9a⁴` in `(0.45432, 0.45434)`. Exactly one law attains
it, and its gap law `F` has support `{2, 3, 4, …} \ {6, 7}`. -/
theorem theorem_one :
    ∃ (α : ℝ) (ν : Measure (ℤ → Bool)) (F : Measure ℕ),
      (∀ a : ℝ, (0.45432 < a ∧ a < 0.45434 ∧
        1 - 4 * a + 4 * a ^ 2 + 4 * a ^ 3 - 9 * a ^ 4 = 0) ↔ a = α) ∧
      0.355293425804 ≤ (1 - 2 * α + 3 * α ^ 2) / 2 ∧
      (1 - 2 * α + 3 * α ^ 2) / 2 < 0.355293425805 ∧
      RenewalLaw ν F ∧ (ν {x | x 0 = true}).toReal = (1 - 2 * α + 3 * α ^ 2) / 2 ∧
      (∀ n : ℕ, F {n} ≠ 0 ↔ 2 ≤ n ∧ n ≠ 6 ∧ n ≠ 7) ∧
      ∀ (ν' : Measure (ℤ → Bool)) (F' : Measure ℕ), RenewalLaw ν' F' →
        (ν' {x | x 0 = true}).toReal ≤ (1 - 2 * α + 3 * α ^ 2) / 2 ∧
        ((ν' {x | x 0 = true}).toReal = (1 - 2 * α + 3 * α ^ 2) / 2 → ν' = ν) := by
  obtain ⟨α, root, lo, hi, ν, ren, dens, supp, best⟩ := densest_renewal.{0}
  refine ⟨α, ν, _, root, lo, hi, renewalLaw_iff.mpr ⟨ren, rfl⟩, dens, fun n => ?_, fun ν' F' h => ?_⟩
  · rw [Measure.map_apply (measurable_spacing ren.measurable 0) (measurableSet_singleton n)]
    exact supp n
  · obtain ⟨b, u⟩ := best coord ν' (renewalLaw_iff.mp h).1
    refine ⟨b, fun e => ?_⟩
    have := u e
    rwa [show (fun (x : ℤ → Bool) i => coord i x) = id from rfl, Measure.map_id] at this
