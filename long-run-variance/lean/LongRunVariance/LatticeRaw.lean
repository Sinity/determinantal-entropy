import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import LongRunVariance.LatticePhase
import LongRunVariance.LatticeDisc

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real
open scoped ComplexConjugate

def latticeRaw (R : ℝ) (z : ℂ) := disc (Complex.exp (latticeArgument R z))

lemma latticeRaw_norm {R : ℝ} (hr : 1 ≤ R) {z : ℂ} (hz : |z.im| ≤ 2/R) :
    ‖latticeRaw R z‖ ≤ 1 := disc_norm (exp_right (argument_im hr hz))

lemma latticeRaw_dist {R : ℝ} (hr : 1 ≤ R) {z : ℂ} (hz : |z.im| ≤ 2/R)
    (u : |z.re| ≤ 2) : ‖latticeRaw R z - 1‖ ≤ 2*exp (-(R/8)) := by
  apply (disc_dist (exp_right (argument_im hr hz)) (Complex.exp_ne_zero _)).trans
  rw [Complex.norm_exp,exp_neg,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by norm_num) (exp_pos _) (exp_le_exp.mpr (argument_re hr u))

lemma latticeRaw_diff {R : ℝ} (hr : 1 ≤ R) {z : ℂ} (hz : |z.im| ≤ 2/R) :
    DifferentiableAt ℂ (latticeRaw R) z := by
  have g : DifferentiableAt ℂ (fun x => Complex.exp (latticeArgument R x)) z := by
    unfold latticeArgument
    fun_prop
  exact (g.sub_const 1).div (g.add_const 1) (disc_nonzero (exp_right (argument_im hr hz)))

lemma disc_inv {w : ℂ} (h : w ≠ 0) : disc w⁻¹ = -disc w := by
  have a : w⁻¹-1 = (1-w)/w := by rw [sub_div,one_div,div_self h]
  have b : w⁻¹+1 = (w+1)/w := by rw [add_div,one_div,div_self h,add_comm]
  rw [disc,disc,a,b,div_div_div_cancel_right₀ h,← neg_sub w 1,neg_div]

lemma latticeRaw_anti (R : ℝ) (z : ℂ) :
    latticeRaw R (z+2*π) = -latticeRaw R z := by
  rw [latticeRaw,latticeRaw,latticeArgument,latticeArgument,add_div,mul_div_cancel_left₀ _ (by norm_num : (2:ℂ) ≠ 0),
    Complex.cos_add_pi,mul_neg,Complex.exp_neg,disc_inv (Complex.exp_ne_zero _)]

#print axioms latticeRaw_norm
#print axioms latticeRaw_dist
#print axioms latticeRaw_diff
#print axioms latticeRaw_anti
end
end LongRunVariance.Symbol.Propagation
