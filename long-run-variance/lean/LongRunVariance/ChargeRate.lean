import LongRunVariance.ChargeTotal

noncomputable section
namespace LongRunVariance.Symbol
open Real

lemma small_cost {n : ℝ} (hn : 2 ≤ n) :
    (n^800)⁻¹*(n+1)^3*(2+12*(100*log n))^2 ≤ 1/17 := by
  have hp : 0 < n := by linarith
  have h1 : 1 ≤ n := by linarith
  have a : (n+1)^3 ≤ (2*n)^3 := pow_le_pow_left₀ (by positivity) (by linarith) _
  have b : (2+12*(100*log n))^2 ≤ (1201*n)^2 :=
    pow_le_pow_left₀ (by linarith [log_nonneg h1]) (by linarith [log_le_self hp.le]) _
  rw [mul_assoc,inv_mul_eq_div,div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 17),one_mul]
  calc
    _ ≤ (2*n)^3 * (1201*n)^2 * 17 := by gcongr
    _ = 196166536*n^5 := by ring
    _ ≤ n^28*n^5 := mul_le_mul_of_nonneg_right
      ((by norm_num : (196166536:ℝ) ≤ 2^28).trans (pow_le_pow_left₀ (by norm_num) hn _))
      (by positivity)
    _ = n^(28+5) := (pow_add _ _ _).symm
    _ ≤ n^800 := pow_le_pow_right₀ h1 (by decide)

#print axioms small_cost
end LongRunVariance.Symbol
