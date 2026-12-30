import LongRunVariance.BeforeJump

namespace LongRunVariance.Symbol
noncomputable section
open Finset Propagation
variable {n : ℕ} {J : Mask n} {s : Fin (n+1) → ℤ}

lemma front_plateau (s : Fin (n+1) → ℤ) (r : Levels J) {i j : Fin (n+1)}
    (hi : i ∈ frontSlots J j) : plateau J s r i = beforeLevel J s r j := by
  obtain ⟨p,q⟩ := mem_front.mp hi
  have e : (jumps J).filter (· ≤ i) = (jumps J).filter (· < j) := by
    ext k
    simp only [mem_filter]
    exact ⟨fun a => ⟨a.1,a.2.trans_lt p⟩,fun a => ⟨a.1,(q k a.1 a.2).le⟩⟩
  simp only [plateau,beforeLevel,e]

theorem front_height (v : compatible s) (j : JumpSlot J) {i : Fin (n+1)}
    (hi : i ∈ frontSlots J j.val) :
    actualAt v i = beforeLevel J s (record J v) j.val +
      ∑ k ∈ (frontSlots J j.val).filter (· ≤ i), embedOdd (v.val k) := by
  obtain ⟨p,q⟩ := mem_front.mp hi
  have u : Iic i ∪ Ioo i j.val = Iio j.val := by
    ext k
    simp only [mem_union,mem_Iic,mem_Ioo,mem_Iio]
    exact ⟨fun h => h.elim (fun a => a.trans_lt p) And.right,
      fun h => (le_or_gt k i).imp id (fun a => ⟨a,h⟩)⟩
  have d : Disjoint (Iic i) (Ioo i j.val) :=
    disjoint_left.mpr fun k a b => (mem_Ioo.mp b).1.not_ge (mem_Iic.mp a)
  have e : (frontSlots J j.val).filter (¬ · ≤ i) = Ioo i j.val := by
    ext k
    simp only [mem_filter,mem_front,not_le,mem_Ioo]
    exact ⟨fun a => ⟨a.2,a.1.1⟩,fun a => ⟨⟨a.2,fun l hl g => (q l hl g).trans a.1⟩,a.1⟩⟩
  have g := before_jump v j
  unfold actualBefore at g
  rw [← u,sum_union d,← sum_filter_add_sum_filter_not (frontSlots J j.val) (· ≤ i),e] at g
  rw [actual_prefix]
  exact add_right_cancel (g.trans (add_assoc _ _ _).symm)

#print axioms front_height
end
end LongRunVariance.Symbol
