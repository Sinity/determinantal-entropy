import LongRunVariance.ArrivalSlots

namespace LongRunVariance.Symbol
noncomputable section
open Finset Propagation
variable {n : ℕ} {J : Mask n} {s : Fin (n+1) → ℤ}

lemma back_plateau (s : Fin (n+1) → ℤ) (r : Levels J) {i j : Fin (n+1)}
    (hi : i ∈ backSlots J j) : plateau J s r (prevSlot i) = plateau J s r j := by
  obtain ⟨p,q⟩ := mem_back.mp hi
  have a : j ≤ prevSlot i := by simp only [prevSlot,Fin.le_def]; omega
  have e : (jumps J).filter (· ≤ prevSlot i) = (jumps J).filter (· ≤ j) := by
    ext k
    simp only [mem_filter]
    exact ⟨fun b => ⟨b.1,le_of_not_gt (fun g => q ⟨k,b.1,g⟩)⟩,
      fun b => ⟨b.1,b.2.trans a⟩⟩
  simp only [plateau,e]

theorem back_height (v : compatible s) (j : JumpSlot J) {i : Fin (n+1)}
    (hi : i ∈ backSlots J j.val) :
    actualAt v (prevSlot i) = plateau J s (record J v) j.val -
      ∑ k ∈ (backSlots J j.val).filter (i ≤ ·), embedOdd (v.val k) := by
  obtain ⟨p,q⟩ := mem_back.mp hi
  have e : (backSlots J j.val).filter (i ≤ ·) = Ici i := by
    ext k
    simp only [mem_filter,mem_back,mem_Ici]
    exact ⟨And.right,fun a => ⟨⟨p.trans_le a,q⟩,a⟩⟩
  have f : Iic (prevSlot i) = Iio i := by
    ext k
    simp only [mem_Iic,mem_Iio,prevSlot,Fin.le_def,Fin.lt_def]
    omega
  have u : Iio i ∪ Ici i = univ := by ext; simp [lt_or_ge]
  have d : Disjoint (Iio i) (Ici i) :=
    disjoint_left.mpr fun k a b => (mem_Iio.mp a).not_ge (mem_Ici.mp b)
  rw [actual_prefix,e,f,eq_sub_iff_add_eq,← sum_union d,u,sum_odd,v.property,
    plateau_jump _ _ _ j.property]
  simp [levelAt,q]

#print axioms back_height
end
end LongRunVariance.Symbol
