import LongRunVariance.SymbolIntegrand

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real MeasureTheory

set_option maxHeartbeats 800000 in
lemma extract_shift (n : ℕ) (R θ : ℝ) (j : ℤ) (x : ℝ) :
    extractMode n R j (x+((-θ/(4*π):ℝ):ℂ)*Complex.I) =
      (factor (-θ) j:ℂ) * (AddCircle.fourier (-j) (x : AddCircle (1:ℝ)) * symbolLine n R θ x) := by
  have p : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [extractMode,symbolLine,← character_real,factor,Complex.ofReal_exp,← mul_assoc,← Complex.exp_add]
  push_cast
  apply congrArg₂ (· * ·)
  · apply congrArg Complex.exp
    rw [mul_add]
    field_simp
    ring_nf
    <;> rw [Complex.I_sq]
    <;> ring
  · apply congrArg (stepSymbol n R)
    field_simp
    <;> ring

def realLine {R : ℝ} (hr : 1 ≤ R) (n : ℕ) :=
  symbolWave hr n (θ := 0) (by rw [abs_zero]; exact div_nonneg (by norm_num) (by linarith))

lemma line_coeff {R θ : ℝ} (hr : 1 ≤ R) (n : ℕ) (hθ : |θ| ≤ 2/R) (j : ℤ) :
    coeff j (symbolWave hr n hθ) =
      ∫ x : ℝ in 0..1, AddCircle.fourier (-j) (x : AddCircle (1:ℝ)) * symbolLine n R θ x := by
  change AddCircle.fourierCoeff _ _ = _
  rw [AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0]
  simp only [div_one,one_smul,zero_add,smul_eq_mul,symbol_lift]

theorem contour_shift {R θ : ℝ} (hr : 1 ≤ R) (n : ℕ) (hθ : |θ| ≤ 2/R) (j : ℤ) :
    coeff j (symbolWave hr n hθ) = (factor θ j:ℂ) * coeff j (realLine hr n) := by
  have h := period_rectangle _ _ (extract_period hr n j) (extract_diff hr n j hθ)
  have e (x : ℝ) : extractMode n R j x =
      AddCircle.fourier (-j) (x : AddCircle (1:ℝ)) * symbolLine n R 0 x := by
    rw [extractMode,character_real,symbolLine,Complex.ofReal_zero,zero_mul,sub_zero]
  simp_rw [e,extract_shift] at h
  rw [intervalIntegral.integral_const_mul] at h
  rw [line_coeff,realLine,line_coeff,h,← mul_assoc,← Complex.ofReal_mul,factor,factor,
    ← exp_add,neg_mul,add_neg_cancel,exp_zero,Complex.ofReal_one,one_mul]

#print axioms contour_shift
end
end LongRunVariance.Symbol.Propagation
