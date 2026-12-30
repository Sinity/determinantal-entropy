import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real MeasureTheory

def majorant (M v : ℝ) := exp (M^2) / √π * exp (-(1/2)*v^2)

lemma majorant_pos (M v : ℝ) : 0 < majorant M v := by
  unfold majorant
  positivity

lemma gaussian_power (M : ℝ) (m : ℕ) :
    Integrable (fun v : ℝ => majorant M v * |v|^m) := by
  have g := (integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)
    (s := (m:ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) m])).abs
  simp only [Real.rpow_natCast,abs_mul,abs_pow,abs_of_pos (exp_pos _)] at g
  apply (g.const_mul (exp (M^2) / √π)).congr
  exact Filter.Eventually.of_forall fun v => by dsimp [majorant]; ring

theorem gaussian_moment (M K : ℝ) (n m : ℕ) :
    Integrable (fun v : ℝ => majorant M v * (1+K*|v|)^n * |v|^m) := by
  induction n generalizing m with
  | zero => simpa using gaussian_power M m
  | succ n ih =>
    apply ((ih m).add ((ih (m+1)).const_mul K)).congr
    exact Filter.Eventually.of_forall fun v => by dsimp; rw [pow_succ,pow_succ]; ring

#print axioms gaussian_moment
end
end LongRunVariance.Symbol.Propagation
