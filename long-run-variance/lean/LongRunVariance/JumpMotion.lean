import LongRunVariance.SlotMotion

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset
variable {n : ℕ} {R N L T : ℝ} {J : Mask n} {s : Fin (n+1) → ℤ} {r : Levels J}

lemma jump_error (p : Grouping R N L s r) (y : Label n) (pres : Preserves ⟨J,r⟩ y)
    (j : JumpSlot J) :
    slotCharge p y j.val ≤
      |leftView s r y j (frontSlots J j.val).card -
        (((beforeLevel J s r j.val+(p j).1.offset:ℤ):ℝ)/2)| +
      |rightView s r y j (backSlots J j.val).card -
        (((plateau J s r j.val+(p j).2.offset:ℤ):ℝ)/2)| := by
  rw [left_view s y pres j j.val _ le_rfl rfl,right_view s y pres j j.val _ le_rfl rfl]
  have g := (mem_filter.mp j.property).2
  simp only [slotCharge,changeLength,g,ite_true,shifted,dif_pos j.property,Subtype.coe_eta,
    shiftedRise,rise,halfDistance,atHeight,Int.cast_add,Int.cast_sub]
  generalize (plateau J s r j.val:ℝ) = a
  generalize (beforeLevel J s r j.val:ℝ) = b
  generalize ((p j).1.offset:ℝ) = c
  generalize ((p j).2.offset:ℝ) = d
  generalize (plateau y.1.val s y.2 j.val:ℝ) = x
  generalize (beforeLevel y.1.val s y.2 j.val:ℝ) = z
  rw [show (a-b-c+d-(x-z))/2 = (z/2-(b+c)/2)-(x/2-(a+d)/2) by ring]
  exact abs_sub _ _

theorem jump_motion (hr : 0 < R) (hn : 0 ≤ N) (ht : 1 ≤ T)
    (hs : T*(1/(100*R)) = 1000*N) (hu : 1/(100*R) ≤ N)
    (p : Grouping R N L s r) (y : Label n) (pres : Preserves ⟨J,r⟩ y) (fit : Fits T p y)
    (j : JumpSlot J) :
    slotCharge p y j.val + ((∑ i, slotCharge p y (forward j i).val) +
      (∑ i, slotCharge p y (reverseOrder j i).val)) ≤
      slotTravel p j + 2*slotPieces p j*(T+1) := by
  rw [left_motion p y pres,right_motion p y pres,slotTravel,slotPieces,Nat.cast_add]
  have a := (p j).1.side_motion hr hn ht hs hu (leftView s r y j) rfl (fit j).1
  have b := (p j).2.side_motion hr hn ht hs hu (rightView s r y j) rfl (fit j).2
  linarith [jump_error p y pres j]

#print axioms jump_motion
end
end LongRunVariance.Symbol.Propagation
