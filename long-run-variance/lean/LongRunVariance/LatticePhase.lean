import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real

def latticeArgument (R : ℝ) (z : ℂ) := (R:ℂ)/4*Complex.cos (z/2)

lemma sinh_small {x : ℝ} (h : |x| ≤ 1) : |sinh x| ≤ 2*|x| := by
  have a := abs_exp_sub_one_le h
  have b := abs_exp_sub_one_le (x := -x) (by rwa [abs_neg])
  rw [abs_neg] at b
  rw [sinh_eq]
  exact abs_le.mpr ⟨by linarith [(abs_le.mp a).1,(abs_le.mp b).2],
    by linarith [(abs_le.mp a).2,(abs_le.mp b).1]⟩

lemma argument_parts (R : ℝ) (z : ℂ) :
    (latticeArgument R z).re = R/4*(cos (z.re/2)*cosh (z.im/2)) ∧
    (latticeArgument R z).im = R/4*(-(sin (z.re/2)*sinh (z.im/2))) := by
  rw [latticeArgument,Complex.cos_eq]
  rw [Complex.div_ofNat_re,Complex.div_ofNat_im,← Complex.ofReal_cos,← Complex.ofReal_cosh,← Complex.ofReal_sin,← Complex.ofReal_sinh]
  simp only [Complex.mul_re,Complex.mul_im,Complex.div_ofNat_re,Complex.div_ofNat_im,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  constructor <;> ring

lemma argument_im {R : ℝ} (hr : 1 ≤ R) {z : ℂ} (hz : |z.im| ≤ 2/R) :
    |(latticeArgument R z).im| ≤ 1 := by
  have p := zero_lt_one.trans_le hr
  have h : |z.im/2| ≤ 1/R := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; rw [show (2:ℝ)/R = 2*(1/R) by ring] at hz; linarith
  have b := sinh_small (h.trans ((div_le_one p).mpr hr))
  rw [(argument_parts _ _).2,abs_mul,abs_of_pos (by positivity : 0 < R/4),
    abs_neg,abs_mul]
  have g := mul_le_of_le_one_left (abs_nonneg (sinh (z.im/2))) (abs_sin_le_one (z.re/2))
  apply (mul_le_mul_of_nonneg_left (g.trans (b.trans (mul_le_mul_of_nonneg_left h
    (by norm_num : (0:ℝ) ≤ 2)))) (by positivity : 0 ≤ R/4)).trans
  field_simp
  <;> linarith

lemma argument_re {R : ℝ} (hr : 1 ≤ R) {z : ℂ} (hz : |z.re| ≤ 2) :
    R/8 ≤ (latticeArgument R z).re := by
  have g : 1/2 ≤ cos (z.re/2) := by
    apply le_trans _ one_sub_sq_div_two_le_cos
    nlinarith [sq_abs z.re,abs_nonneg z.re]
  rw [(argument_parts _ _).1]
  have b := mul_le_mul g (one_le_cosh (z.im/2)) zero_le_one (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left b (by linarith : 0 ≤ R)]

#print axioms argument_im
#print axioms argument_re
end
end LongRunVariance.Symbol.Propagation
