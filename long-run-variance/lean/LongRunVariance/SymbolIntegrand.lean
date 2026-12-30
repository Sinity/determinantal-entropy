import LongRunVariance.SymbolWave
import LongRunVariance.PeriodRectangle

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Function

def extractMode (n : ℕ) (R : ℝ) (j : ℤ) (z : ℂ) :=
  Complex.exp (2*π*Complex.I*(-(j:ℂ))*z)*stepSymbol n R (4*π*z)

lemma character_real (j : ℤ) (x : ℝ) :
    Complex.exp (2*π*Complex.I*(-(j:ℂ))*x) = AddCircle.fourier (-j) (x : AddCircle (1:ℝ)) := by
  rw [AddCircle.fourier_coe_apply,Complex.ofReal_one,div_one,Int.cast_neg]

lemma extract_period {R : ℝ} (hr : 1 ≤ R) (n : ℕ) (j : ℤ) :
    Periodic (extractMode n R j) 1 := by
  have e := character_real j 1
  rw [Complex.ofReal_one,mul_one,AddCircle.coe_period,AddCircle.fourier_eval_zero] at e
  intro z
  rw [extractMode,extractMode,mul_add,mul_one,Complex.exp_add,e,mul_one,mul_add,mul_one,
    symbol_period hr n]

lemma extract_diff {R θ : ℝ} (hr : 1 ≤ R) (n : ℕ) (j : ℤ) (hθ : |θ| ≤ 2/R)
    (z : ℂ) (hz : |z.im| ≤ |(-θ)/(4*π)|) : DifferentiableAt ℂ (extractMode n R j) z := by
  rw [abs_div,abs_neg,abs_of_pos (by positivity : 0 < 4*π),le_div_iff₀ (by positivity)] at hz
  have h : |(4*π*z).im| ≤ 2/R := by
    rw [show (4:ℂ)*π = ((4*π:ℝ):ℂ) by push_cast; rfl,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,add_zero,abs_mul,abs_of_pos (by positivity : 0 < 4*π),mul_comm]
    exact hz.trans hθ
  unfold extractMode
  apply DifferentiableAt.mul (by fun_prop)
  exact (symbol_diff hr n h).comp (f := fun y : ℂ => 4*π*y) z ((hasDerivAt_id' z).const_mul _).differentiableAt

#print axioms extract_period
#print axioms extract_diff
end
end LongRunVariance.Symbol.Propagation
