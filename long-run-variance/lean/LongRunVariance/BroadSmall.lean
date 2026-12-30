import LongRunVariance.BroadScaleBound
namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real

lemma power_small {t R : ℝ} (ht : 100 ≤ t) (hr : R = 100*log t) (hp : 0 < R) :
    t*(t^100)⁻¹ ≤ 1/R^8 := by
  have p : 0 < t := by linarith
  have q : R ≤ t^2 := by
    rw [hr,sq]
    exact mul_le_mul ht (log_le_self p.le) (by linarith) p.le
  rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le q 8) p.le).trans
  rw [← pow_mul,← pow_succ']
  exact pow_le_pow_right₀ (by linarith) (by decide)

lemma run_power {m t : ℕ} (ht : 0 < (t:ℝ)) (hm : m ≤ t) {D : ℝ} (hd : 0 ≤ D) :
    exp (D/t)^m ≤ exp D := by
  rw [← exp_natCast_mul,exp_le_exp]
  exact (mul_le_mul_of_nonneg_right (show (m:ℝ) ≤ t by exact_mod_cast hm)
    (div_nonneg hd ht.le)).trans_eq (by field_simp)

lemma eighth_small {R : ℝ} (hr : 1 ≤ R) : 1/R^8 ≤ 1/R^2 := by
  have rp : 0 < R := by linarith
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hr (by decide))

lemma sixth_small {R : ℝ} (hr : 1 ≤ R) : 1/R^8*R^2 ≤ 1/R^2 := by
  have rp : 0 < R := by linarith
  rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
  exact pow_le_pow_right₀ hr (by decide)

#print axioms power_small
end
end LongRunVariance.Symbol.Propagation
