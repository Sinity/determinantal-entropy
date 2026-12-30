import LongRunVariance.SmoothedLog
import LongRunVariance.LogVariation

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real MeasureTheory

def logMoment (M : ℝ) (n : ℕ) (v : ℝ) :=
  majorant M v * (1+weightConst*|v|)^(n+1)*|v|

lemma logMoment_integrable (M : ℝ) (n : ℕ) : Integrable (logMoment M n) := by
  simpa only [logMoment,pow_one] using! gaussian_moment M weightConst (n+1) 1

lemma logMoment_nonneg (M : ℝ) (n : ℕ) (v : ℝ) : 0 ≤ logMoment M n v :=
  mul_nonneg (mul_nonneg (majorant_pos _ _).le (pow_nonneg
    (add_nonneg zero_le_one (mul_nonneg weightConst_pos.le (abs_nonneg _))) _)) (abs_nonneg _)

lemma log_point_error {R M : ℝ} (hr : 1 ≤ R) {n : ℕ} (hn : n < 46)
    {C : ℝ} (c : LogControl n C) {z : ℂ} (hz : ‖z‖ ≤ M) (x v : ℝ) :
    ‖bell z v * logDraw R n x v - bell z v * logDraw R n x 0‖ ≤
      logMoment M n v * (C/(R*gauge (1/R^8) x^(n+1))) := by
  have p := zero_lt_one.trans_le hr
  have b := log_variation hr hn c x (x+v/R)
  rw [add_sub_cancel_left,abs_div,abs_of_pos p,mul_div_cancel₀ _ p.ne'] at b
  rw [← mul_sub,norm_mul,logDraw,logDraw,zero_div,add_zero,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs]
  apply (mul_le_mul (bell_majorant hz v) b (abs_nonneg _) (majorant_pos _ _).le).trans_eq
  unfold logMoment
  ring

theorem log_error {R M : ℝ} (hr : 1 ≤ R) {n : ℕ} (hn : n < 46)
    {C : ℝ} (c : LogControl n C) {z : ℂ} (hz : ‖z‖ ≤ M) (x : ℝ) :
    ‖logSmooth R z n x - logDraw R n x 0‖ ≤
      (∫ v, logMoment M n v) * (C/(R*gauge (1/R^8) x^(n+1))) := by
  have g := norm_integral_le_of_norm_le
    ((logMoment_integrable M n).mul_const (C/(R*gauge (1/R^8) x^(n+1))))
    (ae_of_all _ (log_point_error hr hn c hz x))
  rw [integral_sub (draw_integrable (zero_lt_one.trans_le hr) hn.le z x)
    ((bell_integrable z).mul_const _),integral_mul_const,bell_mass,one_mul,
    integral_mul_const] at g
  exact g

#print axioms log_error
end
end LongRunVariance.Symbol.Propagation
