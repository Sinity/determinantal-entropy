import LongRunVariance.SlotData
import LongRunVariance.StepSplit
import LongRunVariance.RecordProduct

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset
variable {n : ℕ} {J : Mask n} {s : Fin (n+1) → ℤ}
variable {R N L T : ℝ} {A : ℤ → ℝ}

def recordJump (s : Fin (n+1) → ℤ) (r : Levels J) (g : GoodLevels R N L s r)
    (j : JumpSlot J) : Jump R N L :=
  ⟨_,_,⟨leftStart s r j,leftData s j,(g j).1⟩,⟨rightStart s r j,rightData s j,(g j).2⟩,
    rise J s r j.val⟩

lemma jump_term (h : (jumps J).Nonempty) (v : compatible s) (g : GoodLevels R N L s (record J v))
    (j : JumpSlot J) (A : ℤ → ℝ) (T : ℝ) :
    (recordJump s (record J v) g j).term A T (readPair h v j) =
    stepAdjustment A T (rise J s (record J v) j.val) j (readPair h v j) *
      ((∏ i, likelihood N L J v (forward j i).val) *
      (∏ i, likelihood N L J v (prevSlot (reverseOrder j i).val))) := by
  simp_rw [left_factor h v j,right_factor h v j]
  simp only [recordJump,Jump.term,jumpTerm,Interior.term,interiorTerm,stepAdjustment,jumpAdjustment]
  exact (show ∀ a b c d e : ℝ, a*b*(c*d)*e = a*c*e*(b*d) by intros; ring) _ _ _ _ _

theorem point_split (ht : 1 ≤ T) (h : (jumps J).Nonempty) (sa : ∀ i, A (-i-1) = A i)
    (η : ℝ) (v : compatible s) (g : GoodLevels R N L s (record J v)) :
    expanded η A (broad T) (rawEdge N L) s J v =
      comparison η T N L s ⟨⟨J,h⟩,record J v⟩ *
      ∏ j : JumpSlot J, (recordJump s (record J v) g j).term A T (readPair h v j) := by
  rw [expanded,step_split ht h sa,likelihood_split N L h]
  simp_rw [jump_term h v g]
  simp only [comparison,baseline,prod_mul_distrib]
  ring

#print axioms point_split
end
end LongRunVariance.Symbol.Propagation
