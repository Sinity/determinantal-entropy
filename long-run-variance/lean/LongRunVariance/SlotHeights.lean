import LongRunVariance.RunSlots
import LongRunVariance.OddWalk

namespace LongRunVariance.Symbol
noncomputable section
open Finset Propagation
variable {n : ℕ} {J : Mask n} {s : Fin (n+1) → ℤ}

def actualAt (v : compatible s) (i : Fin (n+1)) := doubled (height v.val i) i
def actualBefore (v : compatible s) (i : Fin (n+1)) := ∑ k ∈ Iio i, embedOdd (v.val k)

lemma actual_prefix (v : compatible s) (i : Fin (n+1)) :
    actualAt v i = ∑ k ∈ Iic i, embedOdd (v.val k) := by
  simp only [actualAt,doubled,height,partialSums,embedOdd,sum_add_distrib,← mul_sum,
    sum_const,Fin.card_Iic,nsmul_eq_mul,mul_one,Nat.cast_add,Nat.cast_one]
  ring

lemma actual_step (v : compatible s) (i : Fin (n+1)) :
    actualAt v i = actualBefore v i + embedOdd (v.val i) := by
  rw [actual_prefix,actualBefore,show Iic i = insert i (Iio i) by ext; simp [le_iff_eq_or_lt],
    sum_insert (by simp),add_comm]

lemma plateau_fixed (v : compatible s) {j : Fin (n+1)} (hj : j ∈ jumps J)
    (late : later J j) : plateau J s (record J v) j = actualAt v j := by
  rw [plateau_jump _ _ _ hj,levelAt]
  rw [dif_pos ⟨hj,late⟩]
  rfl

theorem after_jump (v : compatible s) (j : JumpSlot J) :
    actualAt v j.val = plateau J s (record J v) j.val -
      ∑ i ∈ backSlots J j.val, embedOdd (v.val i) := by
  by_cases late : later J j.val
  · have e : backSlots J j.val = ∅ := by ext; simp [mem_back,late]
    rw [e,sum_empty,sub_zero,plateau_fixed v j.property late]
  have e : backSlots J j.val = Ioi j.val := by ext; simp [mem_back,late]
  have u : Iic j.val ∪ Ioi j.val = univ := by ext; simp [le_or_gt]
  have d : Disjoint (Iic j.val) (Ioi j.val) :=
    disjoint_left.mpr fun i a b => (mem_Ioi.mp b).not_ge (mem_Iic.mp a)
  rw [actual_prefix,e,eq_sub_iff_add_eq,← sum_union d,u,sum_odd,v.property,
    plateau_jump _ _ _ j.property]
  simp [levelAt,late]

#print axioms after_jump
end
end LongRunVariance.Symbol
