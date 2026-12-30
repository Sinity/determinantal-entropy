import LongRunVariance.ShiftBound

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real MeasureTheory

def liftWave (f : Wave) (x : ℝ) := f (x : AddCircle (1:ℝ))

lemma interval_coeff (f : Wave) (j : ℤ) :
    coeff j f = AddCircle.fourierCoeffOn (show (0:ℝ) < 1 by norm_num) (liftWave f) j := by
  change AddCircle.fourierCoeff f j = _
  rw [AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0,AddCircle.fourierCoeffOn_eq_integral]
  simp [liftWave]

def WaveDeriv (f g : Wave) := ∀ x, HasDerivAt (liftWave f) (liftWave g x) x

lemma deriv_coeff {f g : Wave} (h : WaveDeriv f g) {j : ℤ} (hj : j ≠ 0) :
    coeff j g = (2 * π * Complex.I * (j:ℂ)) * coeff j f := by
  have a : Continuous (liftWave g) := g.continuous.comp (by fun_prop : Continuous
    (fun x : ℝ => (x : AddCircle (1:ℝ))))
  have e : liftWave f 1 = liftWave f 0 := by
    unfold liftWave
    rw [AddCircle.coe_period,AddCircle.coe_zero]
  rw [interval_coeff f,interval_coeff g,AddCircle.fourierCoeffOn_of_hasDerivAt
    _ hj (fun x _ => h x) (a.intervalIntegrable _ _),e,sub_self,mul_zero]
  have p : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have q : (j:ℂ) ≠ 0 := by exact_mod_cast hj
  push_cast
  field_simp
  <;> ring

lemma deriv_norm {f g : Wave} (h : WaveDeriv f g) (j : ℤ) :
    |(j:ℝ)| *‖coeff j f‖ ≤ ‖coeff j g‖ := by
  by_cases a : j = 0
  · simp [a]
  rw [deriv_coeff h a,norm_mul,norm_mul,norm_mul,norm_mul,Complex.norm_I,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos pi_pos,Complex.norm_intCast]
  norm_num
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (abs_nonneg _)
    (by linarith [Real.two_le_pi])) (norm_nonneg _)

#print axioms deriv_coeff
#print axioms deriv_norm
end
end LongRunVariance.Symbol.Propagation
