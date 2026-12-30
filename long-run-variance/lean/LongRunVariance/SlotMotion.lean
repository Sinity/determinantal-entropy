import LongRunVariance.SlotView
import LongRunVariance.EndMotion

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset
variable {n : ℕ} {R N L : ℝ} {J : Mask n} {s : Fin (n+1) → ℤ} {r : Levels J}

def slotCharge (p : Grouping R N L s r) (y : Label n) :=
  changeLength ⟨J,r⟩ y (shifted p) (rise y.1.val s y.2)

lemma free_change (p : Grouping R N L s r) (y : Label n) (i : Fin (n+1))
    (h : i ∉ jumps J) :
    slotCharge p y i = |atHeight s y i - (beforeLevel y.1.val s y.2 i:ℝ)/2| := by
  have a : J i ≠ true := fun e => h (mem_filter.mpr ⟨mem_univ _,e⟩)
  rw [atHeight,← empty_change y s i]
  simp [slotCharge,changeLength,emptySource,a]

lemma left_motion (p : Grouping R N L s r) (y : Label n) (pres : Preserves ⟨J,r⟩ y)
    (j : JumpSlot J) :
    (∑ i, slotCharge p y (forward j i).val) =
      motion (leftView s r y j) 0 (frontSlots J j.val).card := by
  rw [motion,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  rw [zero_add,free_change p y _ (front_free (forward j i).property),
    left_view s y pres j _ i.val i.isLt.le (front_rank j i)]
  simp [leftView,view]

lemma right_motion (p : Grouping R N L s r) (y : Label n) (pres : Preserves ⟨J,r⟩ y)
    (j : JumpSlot J) :
    (∑ i, slotCharge p y (reverseOrder j i).val) =
      motion (rightView s r y j) 0 (backSlots J j.val).card := by
  rw [motion,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  have g := (mem_back.mp (reverseOrder j i).property).1
  rw [zero_add,free_change p y _ (back_free (reverseOrder j i).property),
    right_view s y pres j _ i.val i.isLt.le (back_rank j i),
    before_prev _ _ _ _ (by omega),abs_sub_comm]
  simp [rightView,view,atHeight]

#print axioms left_motion
#print axioms right_motion
end
end LongRunVariance.Symbol.Propagation
