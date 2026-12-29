import Thinning

namespace Finite28
open Lean.Grind
set_option linter.unusedSectionVars false

section
variable {R : Type} [CommRing R] {C : List Bool → List Bool → R}

theorem thin_one (C : List Bool → List Bool → R) : thin 1 C = C := by
  have a (v : List Bool) : retain (1 : R) v = 1 := by
    induction v with
    | nil => rfl
    | cons b v ih => cases b <;> simp only [retain, ih] <;> grind
  have d (g : List Bool → R) (w : List Bool) : transition 1 g w = g w := by
    induction w generalizing g with
    | nil => rfl
    | cons b w ih => cases b <;> simp only [transition, ih] <;> grind
  funext v w
  rw [thin, a, d, Semiring.one_mul]

theorem retain_zero (v : List Bool) :
    retain (0 : R) v = if true ∈ v then 0 else 1 := by
  induction v with
  | nil => simp [retain]
  | cons b v ih => cases b <;> simp [retain, ih, Semiring.zero_mul]

variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

/-- At zero retention only the all-zero configuration survives. -/
theorem Law.thin_zero (h : Law C) (v w : List Bool) :
    Finite28.thin 0 C v w = if true ∈ v ++ w then 0 else 1 := by
  have z := h.thin (Std.le_refl (0 : R)) (by grind)
  induction w generalizing v with
  | nil =>
    change I (Finite28.thin 0 C) v = _
    rw [thin_I, List.append_nil]
    induction v with
    | nil => rw [retain, h.norm]; simp [Semiring.one_mul]
    | cons b v ih =>
      cases b
      · rw [retain, h.initial]; simpa using ih
      · simp [retain, Semiring.zero_mul]
  | cons b w ih =>
    have a := z.one v w
    rw [ih, List.append_assoc] at a
    have d := z.split v w
    rw [ih, List.append_assoc] at d
    simp at a d
    cases b <;> simp <;> grind
end

section
variable {S : Type} [Field S] [LE S] [LT S] [Std.IsLinearOrder S]
  [Std.LawfulOrderLT S] [OrderedRing S] {C : List Bool → List Bool → S} {q : S}

/-- Every density between zero and the given density is realized by a law. -/
theorem Law.lower_density (h : Law C) (hq : 0 ≤ q) (hle : q ≤ I C [true]) :
    ∃ D, Law D ∧ I D [true] = q := by
  by_cases e : I C [true] = 0
  · exact ⟨C, h, by grind⟩
  have hp : 0 < I C [true] := by grind
  have a := (Field.IsOrdered.inv_pos_iff.mpr hp)
  have lo := OrderedRing.mul_nonneg hq (show 0 ≤ (I C [true])⁻¹ by grind)
  have hi := OrderedRing.mul_le_mul_of_nonneg_right hle (show 0 ≤ (I C [true])⁻¹ by grind)
  rw [Field.mul_inv_cancel e] at hi
  refine ⟨_, h.thin lo hi, ?_⟩
  rw [thin_density, Semiring.mul_assoc, Field.inv_mul_cancel e, Semiring.mul_one]

theorem Law.lt_of_exclusion (h : Law C) (hq : 0 ≤ q)
    (excludeAt : ∀ D, Law D → I D [true] = q → False) : I C [true] < q := by
  by_cases hle : q ≤ I C [true]
  · obtain ⟨D, hd, he⟩ := h.lower_density hq hle
    exact False.elim (excludeAt D hd he)
  · grind
end
end Finite28
