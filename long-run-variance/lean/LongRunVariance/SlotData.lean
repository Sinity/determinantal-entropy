import LongRunVariance.SlotPrefix
import LongRunVariance.Likelihood

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset
variable {n : ℕ} {J : Mask n} {s : Fin (n+1) → ℤ}

def leftStart (s : Fin (n+1) → ℤ) (r : Levels J) (j : JumpSlot J) :=
  (beforeLevel J s r j.val:ℝ)/2
def rightStart (s : Fin (n+1) → ℤ) (r : Levels J) (j : JumpSlot J) :=
  (plateau J s r j.val:ℝ)/2
def leftData (s : Fin (n+1) → ℤ) (j : JumpSlot J) :=
  fun i => datum s (forward j i).val
def rightData (s : Fin (n+1) → ℤ) (j : JumpSlot J) :=
  fun i => datum s (prevSlot (reverseOrder j i).val)

def GoodLevels (R N L : ℝ) (s : Fin (n+1) → ℤ) (r : Levels J) :=
  ∀ j : JumpSlot J,
    (∀ i, |tilt (scores N L (leftStart s r j) (leftData s j)) i| ≤ 1/(4*R)) ∧
    (∀ i, |tilt (scores N L (rightStart s r j) (rightData s j)) i| ≤ 1/(4*R))

lemma left_factor (h : (jumps J).Nonempty) (v : compatible s) (j : JumpSlot J)
    (N L : ℝ) (i : Fin (frontSlots J j.val).card) :
    likelihood N L J v (forward j i).val =
    edgeFactor N L (leftData s j i) (leftStart s (record J v) j)
      (heightDelta (readPair h v j).1 i) := by
  rw [likelihood,front_plateau _ _ (forward j i).property,front_prefix h v j,
    Int.cast_add,add_sub_cancel_left,odd_prefix]
  rfl

lemma right_factor (h : (jumps J).Nonempty) (v : compatible s) (j : JumpSlot J)
    (N L : ℝ) (i : Fin (backSlots J j.val).card) :
    likelihood N L J v (prevSlot (reverseOrder j i).val) =
    edgeFactor N L (rightData s j i) (rightStart s (record J v) j)
      (heightDelta (readPair h v j).2 i) := by
  rw [likelihood,back_plateau _ _ (reverseOrder j i).property,back_prefix h v j,
    Int.cast_add,add_sub_cancel_left,odd_prefix]
  rfl

#print axioms left_factor
#print axioms right_factor
end
end LongRunVariance.Symbol.Propagation
