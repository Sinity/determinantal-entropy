import LongRunVariance.GaussianShift
import LongRunVariance.GaussianMoment

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real MeasureTheory

theorem bell_majorant {z : ℂ} {M : ℝ} (h : ‖z‖ ≤ M) (v : ℝ) :
    ‖bell z v‖ ≤ majorant M v := by
  have g := pow_le_pow_left₀ (norm_nonneg z) h 2
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply] at g
  rw [bell_norm,majorant,div_mul_eq_mul_div,← Real.exp_add]
  apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
  rw [exp_le_exp]
  nlinarith [sq_nonneg (v-2*z.re)]

theorem bell_integrable (z : ℂ) : Integrable (bell z) := by
  have g : Integrable (majorant ‖z‖) := by simpa using gaussian_power ‖z‖ 0
  exact g.mono' (bell_cont z).aestronglyMeasurable
    (Filter.Eventually.of_forall (bell_majorant le_rfl))

theorem bell_bounded_mul (z : ℂ) {f : ℝ → ℂ} (hf : Continuous f) {C : ℝ}
    (b : ∀ v, ‖f v‖ ≤ C) : Integrable (fun v => bell z v * f v) := by
  apply ((bell_integrable z).norm.mul_const C).mono' ((bell_cont z).mul hf).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun v => by
    change ‖bell z v * f v‖ ≤ ‖bell z v‖ * C
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (b v) (norm_nonneg _)

#print axioms bell_majorant
#print axioms bell_bounded_mul
end
end LongRunVariance.Symbol.Propagation
