import LongRunVariance.GaugeCompare
import LongRunVariance.LogBound

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Set

lemma transport_weight {r s u a C : ℝ} {k : ℕ} (hr : 0 < r) (hu : 0 ≤ u)
    (ha : 0 ≤ a) (h : r ≤ u*s) (b : s^k*a ≤ C) : a ≤ u^k*C/r^k := by
  apply (le_div_iff₀ (pow_pos hr k)).mpr
  rw [mul_comm]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le h k) ha).trans
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left b (pow_nonneg hu _)

theorem log_variation {R : ℝ} (hr : 1 ≤ R) {n : ℕ} (hn : n < 46) {C : ℝ}
    (c : LogControl n C) (x y : ℝ) :
    |iteratedDeriv n (logBase (1/R^8)) y - iteratedDeriv n (logBase (1/R^8)) x| ≤
      ((1+weightConst*(R*|y-x|))^(n+1)*C/gauge (1/R^8) x^(n+1))*|y-x| := by
  have p := zero_lt_one.trans_le hr
  have e : 0 < 1/R^8 := by positivity
  have d := (contDiff_nat_iff_iteratedDeriv (n := 46)).mp (logBase_smooth e) |>.2 n hn
  have b (z : ℝ) (hz : z ∈ uIcc x y) :
      ‖deriv (iteratedDeriv n (logBase (1/R^8))) z‖ ≤
        (1+weightConst*(R*|y-x|))^(n+1)*C/gauge (1/R^8) x^(n+1) := by
    rw [Real.norm_eq_abs,← iteratedDeriv_succ]
    exact transport_weight (gauge_pos e x) (add_nonneg zero_le_one
      (mul_nonneg weightConst_pos.le (mul_nonneg p.le (abs_nonneg _))))
      (abs_nonneg _) (gauge_compare hr hz) (c.2 _ e z)
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (d z).hasDerivAt.hasDerivWithinAt) b (convex_uIcc x y)
    left_mem_uIcc right_mem_uIcc

#print axioms log_variation
end
end LongRunVariance.Symbol.Propagation
