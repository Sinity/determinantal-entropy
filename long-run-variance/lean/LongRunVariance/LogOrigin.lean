import LongRunVariance.LogSymmetry
import LongRunVariance.LogVariation

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Set

lemma base_zero : baseValue 0 = 1 := by
  rw [baseValue,angleJet_start,show angle 0 = 0 by simp [angle],
    target_zero (by norm_num),Complex.one_re]

lemma gauge_zero {ε : ℝ} (h : 0 < ε) : 1 ≤ gauge ε 0 := by
  apply le_of_pow_le_pow_left₀ (by decide : (47:ℕ) ≠ 0) (gauge_pos h 0).le
  rw [one_pow,gauge_pow h,thick,base_zero]
  exact le_add_of_nonneg_right h.le

lemma log_stationary (ε : ℝ) : deriv (logBase ε) 0 = 0 := by
  have e : (fun x => logBase ε (-x)) = logBase ε := by
    ext x
    rw [logBase,logBase,thick,thick,base_even]
  have g := congrArg (fun f : ℝ → ℝ => deriv f 0) e
  rw [deriv_comp_neg,neg_zero] at g
  linarith

lemma log_slope {R C : ℝ} (hr : 1 ≤ R) (c : LogControl 1 C) (y : ℝ) :
    |deriv (logBase (1/R^8)) y| ≤ (1+weightConst*(R*|y|))^2*C*|y| := by
  have p := zero_lt_one.trans_le hr
  have g := log_variation hr (by decide : 1 < 46) c 0 y
  rw [iteratedDeriv_one,log_stationary,sub_zero,sub_zero] at g
  exact g.trans (mul_le_mul_of_nonneg_right (div_le_self (mul_nonneg (sq_nonneg _) c.1)
    (one_le_pow₀ (gauge_zero (by positivity)))) (abs_nonneg _))

theorem log_quadratic {R C : ℝ} (hr : 1 ≤ R) (c : LogControl 1 C) (y : ℝ) :
    |logBase (1/R^8) y - logBase (1/R^8) 0| ≤ (1+weightConst*(R*|y|))^2*C*|y|^2 := by
  have p := zero_lt_one.trans_le hr
  have d := (logBase_smooth (by positivity : 0 < 1/R^8)).differentiable (by norm_num)
  have b (z : ℝ) (hz : z ∈ uIcc 0 y) :
      ‖deriv (logBase (1/R^8)) z‖ ≤ (1+weightConst*(R*|y|))^2*C*|y| := by
    have a : |z| ≤ |y| := by simpa using Real.dist_left_le_of_mem_uIcc hz
    rw [Real.norm_eq_abs]
    apply (log_slope hr c z).trans
    have wc : 0 ≤ weightConst := weightConst_pos.le
    have cp := c.1
    gcongr
  have g := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (d z).hasDerivAt.hasDerivWithinAt) b (convex_uIcc 0 y)
    left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs,sub_zero,Real.norm_eq_abs,mul_assoc _ |y|,← sq] at g
  exact g

#print axioms log_quadratic
end
end LongRunVariance.Symbol.Propagation
