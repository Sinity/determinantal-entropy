import LongRunVariance.RawSplit
import LongRunVariance.SlotSum

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset
variable {n : ℕ} {J : Mask n} {s : Fin (n+1) → ℤ}
variable {R N L T C : ℝ} {A : ℤ → ℝ}

lemma raw_free (ht : 1 ≤ T) (h : (jumps J).Nonempty) (sa : ∀ i, A (-i-1) = A i)
    (η N L : ℝ) (r : Levels J) (f : Free J) :
    recordPoint η T N L A s ⟨⟨J,h⟩,r⟩ f = rawScale η T N L s h r *
      ∏ j : JumpSlot J, rawPair A T N L s r j (readSlots h f j) := by
  let v := (recordEquiv J s h).symm (r,f)
  have e : (record J v,readFree J v) = (r,f) := (recordEquiv J s h).apply_symm_apply _
  have g := raw_split ht h sa η N L v
  unfold readPair at g
  have p : record J v = r := congrArg Prod.fst e
  have q : readFree J v = f := congrArg Prod.snd e
  rw [p,q] at g
  exact g

theorem raw_record (ht : 1 ≤ T) (hn : 0 ≤ N) (ha : Summable A)
    (h : (jumps J).Nonempty) (sa : ∀ i, A (-i-1) = A i)
    (η L : ℝ) (s : Fin (n+1) → ℤ) (r : Levels J) :
    actualWeight η A (broad T) (rawEdge N L) s ⟨⟨J,h⟩,r⟩ = rawScale η T N L s h r *
      ∏ j : JumpSlot J, ∑' p, rawPair A T N L s r j p := by
  have a (j : JumpSlot J) : Summable (rawPair A T N L s r j) :=
    pair_finite (walk_weight_sum ha hn L (padData (leftData s j)) (beforeLevel J s r j.val)
      (frontSlots J j.val).card)
      (walk_weight_sum ha hn L (padData (rightData s j)) (plateau J s r j.val)
      (backSlots J j.val).card) (fun i => displacement (oddSteps i))
      (fun i => displacement (oddSteps i)) ht (rise J s r j.val)
  have g := slot_sum StepPair (rawPair A T N L s r) (fun j => ∑' p, rawPair A T N L s r j p)
    (fun j => (a j).hasSum)
  have f : HasSum (recordPoint η T N L A s ⟨⟨J,h⟩,r⟩)
      (rawScale η T N L s h r * ∏ j : JumpSlot J, ∑' p, rawPair A T N L s r j p) :=
    ((readSlots h).hasSum_iff.mpr (g.mul_left _)).congr_fun (raw_free ht h sa η N L r)
  rw [actualWeight,sum_free _ _ _ _ _ _ h]
  exact f.tsum_eq

#print axioms raw_record
end
end LongRunVariance.Symbol.Propagation
