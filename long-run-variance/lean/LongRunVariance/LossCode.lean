import LongRunVariance.LossIndex
import LongRunVariance.RecordCode
import LongRunVariance.GroupCode

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real
open scoped Classical
variable {n : ℕ} {R N L : ℝ} {s : Fin (n+1) → ℤ}

def emptySource (n : ℕ) : Source n := ⟨fun _ => false,fun _ => 0⟩

lemma empty_no_jump (n : ℕ) : ¬ (jumps (emptySource n).1).Nonempty := by
  simp [emptySource,jumps]

def emptyRun (N L : ℝ) (s : Fin (n+1) → ℤ) : Run :=
  ⟨0,n+1,0,emptyScores s N L⟩

def selectedRuns (R N L : ℝ) (s : Fin (n+1) → ℤ) (x : Source n) :=
  if (jumps x.1).Nonempty then (slotList x.1).flatMap (slotSelection R N L s x.2)
  else [emptyRun N L s]

def groupCode (hr : 0 < R) (i : GroupIndex R N L s) :
    CutGroup (1/(100*R)) n (selectedRuns R N L s) where
  src := forgetLevel i.1.val
  cuts := recordCode hr i.2
  nonempty := record_nonempty hr i.2 i.1.property
  selected := by
    rw [selectedRuns,if_pos (show (jumps (forgetLevel i.1.val).1).Nonempty from i.1.val.1.property)]
    exact record_select hr i.2

def emptyCode (hr : 0 < R) (p : EmptyIndex R N L s) :
    CutGroup (1/(100*R)) n (selectedRuns R N L s) where
  src := emptySource n
  cuts := [⟨emptyRun N L s,p.val.val,p.val.property,empty_bad (by positivity) s p.property.1⟩]
  nonempty := List.cons_ne_nil _ _
  selected := by rw [selectedRuns,if_neg (empty_no_jump n)]; rfl

def lossCode (hr : 0 < R) : LossIndex R N L s →
    CutGroup (1/(100*R)) n (selectedRuns R N L s) :=
  Sum.elim (groupCode hr) (emptyCode hr)

lemma group_inj (hr : 0 < R) :
    Function.Injective (groupCode (s := s) (N := N) (L := L) hr) := by
  rintro ⟨i,p⟩ ⟨j,q⟩ e
  have a : i = j := Subtype.ext (forget_inj (congrArg CutGroup.src e))
  subst j
  have b : p = q := record_inj hr (congrArg CutGroup.cuts e)
  rw [b]

lemma separate (hr : 0 < R) (i : GroupIndex R N L s) (p : EmptyIndex R N L s) :
    groupCode hr i ≠ emptyCode hr p := by
  intro e
  have a : i.1.val.1.val = (emptySource n).1 := congrArg (fun x => x.src.1) e
  exact empty_no_jump n (a ▸ i.1.val.1.property)

theorem loss_inj (hr : 0 < R) :
    Function.Injective (lossCode (s := s) (N := N) (L := L) hr) := by
  rintro (i|i) (j|j) e
  · exact congrArg Sum.inl (group_inj hr e)
  · exact (separate hr i j e).elim
  · exact (separate hr j i e.symm).elim
  · have a := congrArg CutGroup.cuts e
    change [_] = [_] at a
    have b : i.val.val = j.val.val := congrArg CutRun.pieces (List.cons.inj a).1
    exact congrArg Sum.inr (Subtype.ext (Subtype.ext b))

#print axioms loss_inj
end
end LongRunVariance.Symbol.Propagation
