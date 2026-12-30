import LongRunVariance.GaussianDom

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real MeasureTheory

def bellD (z : ℂ) (v : ℝ) := bell z v * (2*((v:ℂ)-z))

lemma bell_deriv (z : ℂ) (v : ℝ) :
    HasDerivAt (fun w => bell w v) (bellD z v) z := by
  have g := (((((hasDerivAt_id' z).const_sub (v:ℂ)).pow 2).neg).cexp).div_const
    ((√π:ℝ):ℂ)
  unfold bellD bell
  convert g using 1
  norm_num
  <;> ring

def majorantD (M v : ℝ) := 2 * (majorant M v * |v| + majorant M v * M)

lemma majorantD_int (M : ℝ) : Integrable (majorantD M) := by
  have a : Integrable (majorant M) := by simpa using gaussian_power M 0
  have b : Integrable (fun v => majorant M v * |v|) := by simpa using gaussian_power M 1
  exact (b.add (a.mul_const M)).const_mul 2

lemma bellD_bound {z : ℂ} {M : ℝ} (h : ‖z‖ ≤ M) (v : ℝ) :
    ‖bellD z v‖ ≤ majorantD M v := by
  have b := norm_sub_le (v:ℂ) z
  rw [Complex.norm_real,Real.norm_eq_abs] at b
  rw [bellD,norm_mul,norm_mul,Complex.norm_ofNat]
  apply (mul_le_mul (bell_majorant h v)
    (mul_le_mul_of_nonneg_left (b.trans (add_le_add_right h _)) (by norm_num : (0:ℝ) ≤ 2))
    (by positivity) (majorant_pos _ _).le).trans_eq
  unfold majorantD
  ring

#print axioms bell_deriv
#print axioms bellD_bound
end
end LongRunVariance.Symbol.Propagation
