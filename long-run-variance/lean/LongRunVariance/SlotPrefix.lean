import LongRunVariance.JumpSteps
import LongRunVariance.FrontHeight
import LongRunVariance.BackHeight

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Finset
variable {n : ℕ} {J : Mask n} {s : Fin (n+1) → ℤ}

lemma prefix_order {m : ℕ} {S : Finset (Fin (n+1))} (e : Fin m ≃ S) (i : Fin m)
    (p : Fin (n+1) → Prop) [DecidablePred p] (hp : ∀ k, p (e k).val ↔ k ≤ i)
    (f : Fin (n+1) → ℤ) :
    (∑ k ∈ Iic i, f (e k).val) = ∑ l ∈ S.filter p, f l := by
  rw [show Iic i = univ.filter (· ≤ i) by ext; simp,sum_filter,sum_filter]
  have g := (e.sum_comp (fun j => if p j.val then f j.val else 0)).trans
    (sum_attach S (fun j => if p j then f j else 0))
  simp_rw [hp] at g
  exact g

theorem front_prefix (h : (jumps J).Nonempty) (v : compatible s) (j : JumpSlot J)
    (i : Fin (frontSlots J j.val).card) :
    actualAt v (forward j i).val = beforeLevel J s (record J v) j.val +
      partialSums (oddSteps (readPair h v j).1) i := by
  rw [front_height v j (forward j i).property]
  exact congrArg (_ + ·) (prefix_order (forward j).toEquiv i (· ≤ (forward j i).val)
    (fun k => (forward j).le_iff_le) (fun l => embedOdd (v.val l))).symm

theorem back_prefix (h : (jumps J).Nonempty) (v : compatible s) (j : JumpSlot J)
    (i : Fin (backSlots J j.val).card) :
    actualAt v (prevSlot (reverseOrder j i).val) = plateau J s (record J v) j.val +
      partialSums (oddSteps (readPair h v j).2) i := by
  have p (k) : (reverseOrder j i).val ≤ (reverseOrder j k).val ↔ k ≤ i := by
    change reverseSlot j i.rev ≤ reverseSlot j k.rev ↔ _
    rw [(reverseSlot j).le_iff_le,Fin.rev_le_rev]
  rw [back_height v j (reverseOrder j i).property,
    ← prefix_order (reverseOrder j) i ((reverseOrder j i).val ≤ ·) p,
    sub_eq_add_neg,← sum_neg_distrib]
  apply congrArg (_ + ·)
  apply sum_congr rfl
  intro k _
  change -embedOdd (v.val (reverseOrder j k).val) = embedOdd (-v.val (reverseOrder j k).val-1)
  unfold embedOdd
  ring

#print axioms front_prefix
#print axioms back_prefix
end
end LongRunVariance.Symbol.Propagation
