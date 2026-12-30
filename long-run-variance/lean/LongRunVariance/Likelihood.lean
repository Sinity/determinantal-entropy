import LongRunVariance.ArrivalSlots
import LongRunVariance.Kernel

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset
variable {n : ℕ} {J : Mask n} {s : Fin (n+1) → ℤ}

def datum (s : Fin (n+1) → ℤ) (i : Fin (n+1)) := (doubled (s i) i:ℝ)/2

def likelihood (N L : ℝ) (J : Mask n) (v : compatible s) (i : Fin (n+1)) :=
  edgeFactor N L (datum s i) ((plateau J s (record J v) i:ℝ)/2)
    (((actualAt v i:ℝ)-(plateau J s (record J v) i:ℝ))/2)

lemma likelihood_fixed (N L : ℝ) (v : compatible s) (i : Fin (n+1)) (h : i ∈ jumps J)
    (late : later J i) : likelihood N L J v i = 1 := by
  simp [likelihood,plateau_fixed v h late,edgeFactor]

lemma likelihood_edge (N L : ℝ) (J : Mask n) (v : compatible s) (j : Fin n) :
    rawEdge N L (forced s v.val j) =
    halfEdge N L (doubled (s j.castSucc) j.castSucc - plateau J s (record J v) j.castSucc) *
      likelihood N L J v j.castSucc := by
  rw [edge_decomposition,likelihood,halfEdge,edgeFactor,edgeFactor,← exp_add,← exp_add]
  have e : ∀ a b : ℝ, a+(b-a) = b := by intros; ring
  rw [e,zero_add]
  unfold observed datum Symbol.displacement actualAt logEdge
  rw [Int.cast_sub]
  rw [show ∀ x y : ℝ, (x-y)/2-0 = x/2-y/2 by intros; ring]
  rw [e,show ∀ x y : ℝ, y/2+(x-y)/2 = x/2 by intros; ring]

theorem likelihood_split (N L : ℝ) (h : (jumps J).Nonempty) (v : compatible s) :
    (∏ i : Fin n, rawEdge N L (forced s v.val i)) =
    (∏ i : Fin n, halfEdge N L (doubled (s i.castSucc) i.castSucc -
      plateau J s (record J v) i.castSucc)) *
      ∏ j : JumpSlot J, (∏ i, likelihood N L J v (forward j i).val) *
      (∏ i, likelihood N L J v (prevSlot (reverseOrder j i).val)) := by
  simp_rw [likelihood_edge N L J v]
  rw [prod_mul_distrib,arrival_product h _ (likelihood_fixed N L v)]

#print axioms likelihood_split
end
end LongRunVariance.Symbol.Propagation
