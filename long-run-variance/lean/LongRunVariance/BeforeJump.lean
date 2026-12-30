import LongRunVariance.SlotHeights

namespace LongRunVariance.Symbol
noncomputable section
open Finset Propagation
variable {n : ℕ} {J : Mask n} {s : Fin (n+1) → ℤ}

theorem before_jump (v : compatible s) (j : JumpSlot J) :
    actualBefore v j.val = beforeLevel J s (record J v) j.val +
      ∑ i ∈ frontSlots J j.val, embedOdd (v.val i) := by
  let S := (jumps J).filter (· < j.val)
  unfold actualBefore beforeLevel
  dsimp only
  by_cases h : S.Nonempty
  · let k := S.max' h
    obtain ⟨hk,lt⟩ := mem_filter.mp (max'_mem S h)
    have late : later J k := ⟨j.val,j.property,lt⟩
    have e : levelAt J s (record J v) k = actualAt v k :=
      (plateau_jump J s _ hk).symm.trans (plateau_fixed v hk late)
    have u : Iic k ∪ frontSlots J j.val = Iio j.val := by
      ext i
      rw [mem_union,mem_Iic,mem_front,mem_Iio]
      constructor
      · rintro (a|a)
        · exact a.trans_lt lt
        · exact a.1
      intro a
      rcases le_or_gt i k with b|b
      · exact Or.inl b
      exact Or.inr ⟨a,fun l hl pl => lt_of_le_of_lt (le_max' S l (mem_filter.mpr ⟨hl,pl⟩)) b⟩
    have d : Disjoint (Iic k) (frontSlots J j.val) :=
      disjoint_left.mpr fun i a b => ((mem_front.mp b).2 k hk lt).not_ge (mem_Iic.mp a)
    rw [dif_pos h,e,actual_prefix,← sum_union d,u]
  · have u : frontSlots J j.val = Iio j.val := by
      ext i
      rw [mem_front,mem_Iio]
      exact ⟨And.left,fun a => ⟨a,fun k hk g => (h ⟨k,mem_filter.mpr ⟨hk,g⟩⟩).elim⟩⟩
    rw [dif_neg h,u,zero_add]

theorem jump_balance (v : compatible s) (j : JumpSlot J) :
    embedOdd (v.val j.val) = rise J s (record J v) j.val -
      (∑ i ∈ frontSlots J j.val, embedOdd (v.val i)) +
      (-(∑ i ∈ backSlots J j.val, embedOdd (v.val i))) := by
  have g := actual_step v j.val
  rw [before_jump v j,after_jump v j] at g
  unfold rise
  omega

#print axioms jump_balance
end
end LongRunVariance.Symbol
