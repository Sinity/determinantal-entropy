import LongRunVariance.GoodSplit
import LongRunVariance.PairPartition

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset
variable {n : ℕ} {J : Mask n} {s : Fin (n+1) → ℤ}
variable {R N L T : ℝ} {A : ℤ → ℝ}

def sideCost (N L : ℝ) (s : Fin (n+1) → ℤ) (r : Levels J) (j : JumpSlot J) :=
  sideLog N L (beforeLevel J s r j.val) (leftData s j) +
    sideLog N L (plateau J s r j.val) (rightData s j)

def rawPair (A : ℤ → ℝ) (T N L : ℝ) (s : Fin (n+1) → ℤ) (r : Levels J)
    (j : JumpSlot J) (p : StepPair j) :=
  pairPath A N L T (rise J s r j.val) (beforeLevel J s r j.val) (plateau J s r j.val)
    (leftData s j) (rightData s j) p

lemma raw_pair (h : (jumps J).Nonempty) (v : compatible s) (j : JumpSlot J)
    (A : ℤ → ℝ) (T N L : ℝ) :
    exp (-(sideCost N L s (record J v) j)) * rawPair A T N L s (record J v) j (readPair h v j) =
    stepAdjustment A T (rise J s (record J v) j.val) j (readPair h v j) *
      ((∏ i, likelihood N L J v (forward j i).val) *
      (∏ i, likelihood N L J v (prevSlot (reverseOrder j i).val))) := by
  simp_rw [left_factor h v j,right_factor h v j]
  simp only [rawPair,pairPath,sidePath,side_walk,sideCost,exp_neg,exp_add,
    interiorTerm,stepAdjustment,jumpAdjustment,leftStart,rightStart]
  field_simp
  <;> ring

def rawScale (η T N L : ℝ) (s : Fin (n+1) → ℤ) (h : (jumps J).Nonempty) (r : Levels J) :=
  comparison η T N L s ⟨⟨J,h⟩,r⟩ * ∏ j : JumpSlot J, exp (-(sideCost N L s r j))

theorem raw_split (ht : 1 ≤ T) (h : (jumps J).Nonempty) (sa : ∀ i, A (-i-1) = A i)
    (η N L : ℝ) (v : compatible s) :
    expanded η A (broad T) (rawEdge N L) s J v =
      rawScale η T N L s h (record J v) *
      ∏ j : JumpSlot J, rawPair A T N L s (record J v) j (readPair h v j) := by
  rw [rawScale,mul_assoc,← prod_mul_distrib]
  simp_rw [raw_pair h v]
  rw [expanded,step_split ht h sa,likelihood_split N L h]
  simp only [comparison,baseline,prod_mul_distrib]
  ring

#print axioms raw_split
end
end LongRunVariance.Symbol.Propagation
