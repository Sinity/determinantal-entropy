import LongRunVariance.LogOrigin
import LongRunVariance.LogError

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real MeasureTheory

def localMoment (v : ℝ) := majorant 2 v * (1+weightConst*|v|)^2 * |v|^2

lemma local_bound_point {R C : ℝ} (hr : 1 ≤ R) (c : LogControl 1 C)
    {z : ℂ} (hz : ‖z‖ ≤ 2) (v : ℝ) :
    ‖bell z v * logDraw R 0 0 v - bell z v * logDraw R 0 0 0‖ ≤ localMoment v * (C/R^2) := by
  have p := zero_lt_one.trans_le hr
  have g := log_quadratic hr c (v/R)
  rw [abs_div,abs_of_pos p,mul_div_cancel₀ _ p.ne'] at g
  rw [← mul_sub,norm_mul,logDraw,logDraw,zero_div,zero_add,zero_add,
    iteratedDeriv_zero,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  apply (mul_le_mul (bell_majorant hz v) g (abs_nonneg _) (majorant_pos _ _).le).trans_eq
  unfold localMoment
  ring

theorem log_local : ∃ K : ℝ, 0 ≤ K ∧ ∀ R : ℝ, 1 ≤ R → ∀ z : ℂ, ‖z‖ ≤ 2 →
    ‖logSmooth R z 0 0 - logDraw R 0 0 0‖ ≤ K/R^2 := by
  obtain ⟨C,c⟩ := log_bound 1 (by decide)
  have f : Integrable localMoment := gaussian_moment 2 weightConst 2 2
  have a : 0 ≤ ∫ v, localMoment v := integral_nonneg fun v =>
    mul_nonneg (mul_nonneg (majorant_pos _ _).le (sq_nonneg _)) (sq_nonneg _)
  refine ⟨(∫ v, localMoment v)*C,mul_nonneg a c.1,?_⟩
  intro R hr z hz
  have g := norm_integral_le_of_norm_le (f.mul_const (C/R^2))
    (ae_of_all _ (local_bound_point hr c hz))
  rw [integral_sub (draw_integrable (zero_lt_one.trans_le hr) (by decide : 0 ≤ 46) z 0)
    ((bell_integrable z).mul_const _),integral_mul_const,bell_mass,one_mul,
    integral_mul_const,← mul_div_assoc] at g
  exact g

#print axioms log_local
end
end LongRunVariance.Symbol.Propagation
