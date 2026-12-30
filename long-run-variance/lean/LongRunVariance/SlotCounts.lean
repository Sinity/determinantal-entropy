import LongRunVariance.LossTravel

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset
variable {n : ℕ} {R N L τ : ℝ} {J : Mask n} {s : Fin (n+1) → ℤ} {r : Levels J}

def slotActive (hr : 0 < R) (p : Grouping R N L s r) (j : JumpSlot J) :=
  totalActive ((p j).1.code hr) + totalActive ((p j).2.code hr)

def slotPieces (p : Grouping R N L s r) (j : JumpSlot J) :=
  (p j).1.pieces.length + (p j).2.pieces.length

lemma active_append (a b : List (CutRun τ)) :
    totalActive (a++b) = totalActive a + totalActive b := by simp [totalActive]

lemma delta_append (a b : List (CutRun τ)) :
    (allDeltas (a++b)).length = (allDeltas a).length + (allDeltas b).length := by
  simp [allDeltas,displacements]

lemma side_count {m : ℕ} {u : ℤ} {z : Fin m → ℝ} (hr : 0 < R) (c : SideClass R N L u z) :
    (allDeltas (c.code hr)).length = c.pieces.length := by
  cases c <;> simp [SideClass.code,SideClass.pieces,allDeltas,displacements]

lemma sum_slots (f : JumpSlot J → ℕ) : ((slotList J).map f).sum = ∑ j, f j := by
  let e := ((jumps J).orderIsoOfFin rfl).toEquiv
  rw [slotList,List.map_ofFn,List.sum_ofFn,← e.sum_comp]
  rfl

theorem slot_counts (hr : 0 < R) (p : Grouping R N L s r) :
    totalActive (recordCode hr p) = ∑ j, slotActive hr p j ∧
    (allDeltas (recordCode hr p)).length = ∑ j, slotPieces p j := by
  rw [← sum_slots,← sum_slots,recordCode]
  induction slotList J with
  | nil => simp [totalActive,allDeltas,displacements]
  | cons j js ih =>
    rw [List.flatMap_cons,active_append,delta_append,ih.1,ih.2,slotCode,
      active_append,delta_append,side_count,side_count]
    simp [slotActive,slotPieces]

#print axioms slot_counts
end
end LongRunVariance.Symbol.Propagation
