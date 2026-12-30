import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real MeasureTheory

def bell (z : ℂ) (v : ℝ) : ℂ := Complex.exp (-((v:ℂ)-z)^2) / (√π:ℝ)

lemma bell_cont (z : ℂ) : Continuous (bell z) := by
  unfold bell
  fun_prop

lemma bell_norm (z : ℂ) (v : ℝ) :
    ‖bell z v‖ = exp (z.im^2-(v-z.re)^2) / √π := by
  rw [bell,norm_div,Complex.norm_exp,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sqrt_nonneg _)]
  congr 2
  simp only [sq,Complex.neg_re,Complex.mul_re,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem bell_mass (z : ℂ) : ∫ v : ℝ, bell z v = 1 := by
  have q (w : ℂ) : ∫ v : ℝ, Complex.exp (-((v:ℂ)-w)^2) =
      ((π:ℂ) / -(-1:ℂ)) ^ (1 / 2 : ℂ) := by
    have e (v : ℝ) : -((v:ℂ)-w)^2 = -1*(v:ℂ)^2 + (2*w)*v + -(w^2) := by ring
    simp_rw [e]
    rw [integral_cexp_quadratic (by norm_num : (-1:ℂ).re < 0),
      show -(w^2) - (2*w)^2/(4*(-1)) = 0 by ring,Complex.exp_zero,mul_one]
  have p : ((√π:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  unfold bell
  rw [integral_div,q,← q 0]
  have g : (∫ v : ℝ, Complex.exp (-((v:ℂ)-0)^2)) = (√π:ℝ) := by
    have d := integral_gaussian 1
    rw [div_one] at d
    rw [← d,← integral_complex_ofReal]
    simp
  rw [g,div_self p]

#print axioms bell_mass
end
end LongRunVariance.Symbol.Propagation
