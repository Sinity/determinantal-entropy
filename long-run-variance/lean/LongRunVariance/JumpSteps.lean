import LongRunVariance.ReadSlots
import LongRunVariance.BeforeJump
import LongRunVariance.InteriorTest

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Finset
variable {n : ℕ} {J : Mask n} {s : Fin (n+1) → ℤ}

def readPair (h : (jumps J).Nonempty) (v : compatible s) (j : JumpSlot J) :=
  readSlots h (readFree J v) j

lemma front_delta (h : (jumps J).Nonempty) (v : compatible s) (j : JumpSlot J) :
    displacement (oddSteps (readPair h v j).1) =
      ∑ i ∈ frontSlots J j.val, embedOdd (v.val i) := by
  let f (i : Fin (n+1)) := embedOdd (v.val i)
  exact ((forward j).toEquiv.sum_comp (fun i => f i.val)).trans (sum_attach _ f)

lemma back_delta (h : (jumps J).Nonempty) (v : compatible s) (j : JumpSlot J) :
    displacement (oddSteps (readPair h v j).2) =
      -(∑ i ∈ backSlots J j.val, embedOdd (v.val i)) := by
  let f (i : Fin (n+1)) := embedOdd (v.val i)
  let e := Fin.revPerm.trans (reverseSlot j).toEquiv
  have g := (e.sum_comp (fun i => f i.val)).trans (sum_attach _ f)
  rw [← g,← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  change embedOdd (-v.val (e i).val-1) = -embedOdd (v.val (e i).val)
  unfold embedOdd
  ring

theorem jump_factor {T : ℝ} (ht : 1 ≤ T) (h : (jumps J).Nonempty)
    (v : compatible s) (j : JumpSlot J) :
    broad T (v.val j.val) = halfBroad T (rise J s (record J v) j.val) *
      jumpRatio T (rise J s (record J v) j.val)
        (displacement (oddSteps (readPair h v j).1)) (displacement (oddSteps (readPair h v j).2)) := by
  rw [front_delta,back_delta]
  exact jump_weight ht _ _ _ _ (jump_balance v j)

#print axioms jump_factor
end
end LongRunVariance.Symbol.Propagation
