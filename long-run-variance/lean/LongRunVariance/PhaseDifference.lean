import LongRunVariance.AtomIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real

lemma phase_difference {h : ℝ} (hh : 0 ≤ h) (j : ℤ) :
    ‖phase (h*j)-1‖ ≤ 3*(h/(1+|(j:ℝ)| * h))*|(j:ℝ)| := by
  let x := |(j:ℝ)| *h
  have p : 0 ≤ x := by unfold x; positivity
  have a : ‖phase (h*j)-1‖ ≤ x := by
    rw [phase,mul_comm _ Complex.I]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq (by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hh,mul_comm])
  have b : ‖phase (h*j)-1‖ ≤ 2 := by
    apply (norm_sub_le _ _).trans
    rw [phase_norm,norm_one]
    norm_num
  rw [← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have g := mul_le_mul_of_nonneg_right b p
  unfold x at a g
  linarith

lemma phase_second (t h : ℝ) (j : ℤ) :
    phase ((t+2*h)*j) - 2*phase ((t+h)*j) + phase (t*j) =
      phase (t*j)*(phase (h*j)-1)^2 := by
  have add (x y : ℝ) : phase (x+y) = phase x*phase y := by
    rw [phase,phase,phase,Complex.ofReal_add,add_mul,Complex.exp_add]
  rw [two_mul h,add_mul,add_mul,add_mul,add,add,add]
  ring

#print axioms phase_difference
#print axioms phase_second
end
end LongRunVariance.Symbol.Propagation
