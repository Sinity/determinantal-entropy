import LongRunVariance.JumpMotion

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset
variable {n : ℕ} {R N L T : ℝ} {J : Mask n} {s : Fin (n+1) → ℤ} {r : Levels J}

theorem assigned_motion (hr : 0 < R) (hn : 0 ≤ N) (ht : 1 ≤ T)
    (hs : T*(1/(100*R)) = 1000*N) (hu : 1/(100*R) ≤ N)
    (h : (jumps J).Nonempty) (p : Grouping R N L s r)
    (y : Label n) (pres : Preserves ⟨J,r⟩ y) (fit : Fits T p y) :
    (∑ i, slotCharge p y i) ≤
      recordTravel p + 2*(allDeltas (recordCode hr p)).length*(T+1) := by
  rw [split_sum J,free_slot_sum h,← sum_add_distrib,recordTravel,(slot_counts hr p).2,
    Nat.cast_sum,Finset.mul_sum,sum_mul,← sum_add_distrib]
  exact sum_le_sum fun j _ => jump_motion hr hn ht hs hu p y pres fit j

#print axioms assigned_motion
end
end LongRunVariance.Symbol.Propagation
