-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import Past.Symbol

/-! Stationarity on the integers and the complementary process. -/
noncomputable section
namespace Past
open MeasureTheory Finset
open Matrix hiding row
open scoped ComplexOrder ComplexConjugate

/-- Exchange zeros and ones. -/
def swap {V : Type} (ω : V → Bool) : V → Bool := fun i => !ω i

/-- Translation of a configuration. -/
def shift (a : ℤ) (ω : ℤ → Bool) : ℤ → Bool := fun i => ω (i + a)

lemma meas_swap {V : Type} : Measurable (swap : (V → Bool) → V → Bool) :=
  Measurable.of_eval fun i => (measurable_of_finite _).comp (measurable_pi_apply i)

lemma meas_shift (a : ℤ) : Measurable (shift a) :=
  Measurable.of_eval fun i => measurable_pi_apply (i + a)

lemma swap_swap {V : Type} (ω : V → Bool) : swap (swap ω) = ω := by funext i; simp [swap]

namespace Symbol
variable (s : Symbol) {μ : Measure (ℤ → Bool)}

/-- Exchanging zeros and ones gives the process with symbol 1 - f. -/
theorem swap_dpp (h : IsDPP μ s.kernel) : IsDPP (μ.map swap) s.dual.kernel := by
  have := h.prob
  refine ⟨inferInstance, fun S => ?_⟩
  have m : MeasurableSet {ω : ℤ → Bool | ∀ i ∈ S, ω i = true} := meas_ones S
  rw [map_measureReal_apply meas_swap m]
  have e : swap ⁻¹' {ω : ℤ → Bool | ∀ i ∈ S, ω i = true} = {ω | ∀ a : S, ω a.1 = false} := by
    ext ω; simp [swap]
  rw [e, family h (Subtype.val_injective (p := (· ∈ S))) fun _ => false, mass_det s.kernel_herm,
    ← s.one_sub]
  rfl

lemma kernel_shift (a i j : ℤ) : s.kernel (i + a) (j + a) = s.kernel i j := by
  simp [kernel]

/-- The process is stationary. -/
theorem stationary (h : IsDPP μ s.kernel) (a : ℤ) : μ.map (shift a) = μ := by
  have := h.prob
  refine s.exists_unique.unique ⟨inferInstance, fun S => ?_⟩ h
  have m : MeasurableSet {ω : ℤ → Bool | ∀ i ∈ S, ω i = true} := meas_ones S
  rw [map_measureReal_apply (meas_shift a) m]
  have e : shift a ⁻¹' {ω : ℤ → Bool | ∀ i ∈ S, ω i = true} =
      {ω | ∀ b : S, ω (b.1 + a) = true} := by
    ext ω; simp [shift]
  have inj : Function.Injective fun b : S => b.1 + a := fun b c q => Subtype.ext (by simpa using q)
  rw [e, family h inj fun _ => true, mass_det s.kernel_herm]
  congr 1
  ext b c
  simp [pattern, row, kernel_shift]

lemma real_shift (h : IsDPP μ s.kernel) (a : ℤ) {A : Set (ℤ → Bool)} (hA : MeasurableSet A) :
    μ.real (shift a ⁻¹' A) = μ.real A := by
  rw [← map_measureReal_apply (meas_shift a) hA, s.stationary h a]

end Symbol
end Past
