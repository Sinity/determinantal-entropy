import LongRunVariance.JetEndpoints
import LongRunVariance.JetDifference

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real

def edgeConst := 4*(9*tailConst (1/24))

theorem edgeConst_pos : 0 < edgeConst := by
  have g := tailConst_pos (by norm_num : (0:ℝ)<1/24)
  unfold edgeConst
  positivity

theorem jet_top {t : ℝ} (ht : |t| ≤ 1) :
    ‖angleJet 46 t‖ ≤ edgeConst*(1-|t|) := by
  have d (x : ℝ) :
      ‖angleJet 46 (x+2*(1-|t|)) - 2*angleJet 46 (x+(1-|t|)) + angleJet 46 x‖ ≤
        edgeConst*(1-|t|) :=
    jet_difference (by norm_num) (sub_nonneg.mpr ht) (by linarith [abs_nonneg t]) x
  rcases le_total 0 t with e|e
  · have g := d t
    rw [abs_of_nonneg e] at ht g ⊢
    rw [jet_right le_rfl (by linarith) (by linarith),
      jet_right le_rfl (by linarith) (by linarith),mul_zero,sub_zero,zero_add] at g
    exact g
  · have g := d (-2-t)
    rw [abs_of_nonpos e] at ht g ⊢
    rw [show -2-t+2*(1- -t) = t by ring,
      show -2-t+(1- -t) = -1 by ring,
      jet_left le_rfl (by norm_num) le_rfl,jet_left (t := -2-t) le_rfl (by linarith) (by linarith),
      mul_zero,sub_zero,add_zero] at g
    exact g

#print axioms jet_top
end
end LongRunVariance.Symbol.Propagation
