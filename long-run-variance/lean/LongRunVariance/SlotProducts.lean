import LongRunVariance.ReadSlots

namespace LongRunVariance.Symbol
noncomputable section
open Finset
variable {n : ℕ} {J : Mask n}

lemma split_slots (J : Mask n) (f : Fin (n+1) → ℝ) :
    (∏ i, f i) = (∏ i : JumpSlot J, f i.val) * ∏ i : FreeSlot J, f i.val := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ jumps J) f]
  congr 2
  all_goals ext i; simp

def reverseOrder (j : JumpSlot J) := Fin.revPerm.trans (reverseSlot j).toEquiv

theorem slot_product (h : (jumps J).Nonempty) (f : FreeSlot J → ℝ) :
    (∏ i, f i) = ∏ j : JumpSlot J,
      (∏ i, f ⟨(forward j i).val,front_free (forward j i).property⟩) *
      (∏ i, f ⟨(reverseOrder j i).val,back_free (reverseOrder j i).property⟩) := by
  rw [← (slotEquiv h).prod_comp f,Fintype.prod_sigma]
  apply prod_congr rfl
  intro j _
  rw [Fintype.prod_sum_type]
  exact congrArg₂ (· * ·)
    ((forward j).toEquiv.prod_comp (fun i => f ⟨i.val,front_free i.property⟩)).symm
    ((reverseOrder j).prod_comp (fun i => f ⟨i.val,back_free i.property⟩)).symm

theorem free_product (h : (jumps J).Nonempty) (f : Free J)
    {A : ℤ → ℝ} (sa : ∀ i, A (-i-1) = A i) :
    (∏ i, A (f i)) = ∏ j : JumpSlot J,
      (∏ i, A ((readSlots h f j).1 i)) * (∏ i, A ((readSlots h f j).2 i)) := by
  rw [slot_product h]
  apply prod_congr rfl
  intro j _
  simp only [read_left,read_right,sa]
  rfl

#print axioms free_product
end
end LongRunVariance.Symbol
