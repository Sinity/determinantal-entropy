import LongRunVariance.FixedRate

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real

lemma exponent_rate {t N R T L : ℝ} (ht : 0 < t) (hn : 1 ≤ N) (hr : 0 < R)
    (hT : T = 100000*R*N) (hl : L^2 = t*T^2) :
    -(200*N*R)/R+(t*N/L^2)*(200*N*R)^2/2 ≤ -(100*N) := by
  have hp : 0 < N := by linarith
  rw [hl,hT]
  field_simp
  <;> nlinarith

theorem exception_rate {m : ℕ} (hm : 100 ≤ (m:ℝ)) {N R T L : ℝ}
    (hn : 1 ≤ N) (he : N = log m) (hr : R = 100*N)
    (hT : T = 100000*R*N) (hl : L^2 = m*T^2) (D : ℝ) :
    exp (D/m)^m*(m*(2*exp (-(200*N*R)/R+(m*N/L^2)*(200*N*R)^2/2))) ≤
      (2*exp D)/R^8 := by
  have mp : 0 < (m:ℝ) := by linarith
  have rp : 0 < R := by linarith
  have g : exp (-(200*N*R)/R+(m*N/L^2)*(200*N*R)^2/2) ≤ ((m:ℝ)^100)⁻¹ := by
    apply (exp_le_exp.mpr (exponent_rate mp hn rp hT hl)).trans_eq
    rw [exp_neg,he,show (100:ℝ) = ((100:ℕ):ℝ) by norm_num,exp_natCast_mul,exp_log mp]
  have r : R ≤ (m:ℝ)^2 := by
    rw [hr,he,sq]
    exact mul_le_mul hm (log_le_self mp.le) (by linarith) mp.le
  have q : (m:ℝ)*R^8 ≤ (m:ℝ)^100 := by
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ rp.le r 8) mp.le).trans
    rw [← pow_mul,← pow_succ']
    exact pow_le_pow_right₀ (by linarith) (by decide)
  rw [← exp_natCast_mul,show (m:ℝ)*(D/m) = D by field_simp]
  apply le_trans (b := exp D*(m*(2*((m:ℝ)^100)⁻¹)))
  · gcongr
  · field_simp
    <;> exact (mul_le_mul_iff_right₀ mp).mp (q.trans_eq (pow_succ' (m:ℝ) 99))

#print axioms exception_rate
end
end LongRunVariance.Symbol.Propagation
