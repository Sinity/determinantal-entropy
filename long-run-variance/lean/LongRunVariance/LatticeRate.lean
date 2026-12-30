import LongRunVariance.LatticeScale

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Filter

lemma lattice_price {t : ℝ} (ht : 8*100^8 ≤ t) :
    latticeCost (100*log t) * (t*(100*log t)^8) ≤ 1 := by
  have p : 1 ≤ t := by linarith
  have q := zero_lt_one.trans_le p
  have g : exp (-(100*log t/8)) ≤ (t^10)⁻¹ := by
    rw [exp_neg,inv_le_inv₀ (by positivity) (by positivity),← exp_log q]
    rw [← exp_nat_mul,log_exp,exp_le_exp]
    norm_num
    linarith [log_nonneg p]
  have b : (100*log t)^8 ≤ (100*t)^8 :=
    pow_le_pow_left₀ (mul_nonneg (by norm_num) (log_nonneg p))
      (mul_le_mul_of_nonneg_left (log_le_self q.le) (by norm_num)) _
  unfold latticeCost
  apply (mul_le_mul (mul_le_mul_of_nonneg_left g (by norm_num : (0:ℝ) ≤ 8))
    (mul_le_mul_of_nonneg_left b q.le) (by positivity) (by positivity)).trans
  rw [mul_right_comm,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
  calc
    _ = (8*100^8)*t^9 := by ring
    _ ≤ t*t^9 := mul_le_mul_of_nonneg_right ht (by positivity)
    _ = t^10 := by ring

theorem lattice_eventual : ∀ᶠ n : ℕ in atTop,
    latticeCost (100*log n) ≤ 1/((n:ℝ)*(100*log n)^8) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (8*100^8:ℝ))] with n hn
  change 8*100^8 ≤ (n:ℝ) at hn
  have p : 1 < (n:ℝ) := by linarith
  have g := log_pos p
  exact (le_div_iff₀ (by positivity)).mpr (lattice_price hn)

#print axioms lattice_eventual
end
end LongRunVariance.Symbol.Propagation
