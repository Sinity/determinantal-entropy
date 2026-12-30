import LongRunVariance.PaperScale

noncomputable section
namespace LongRunVariance.Symbol
open Real Filter

lemma doubled_bounds {C L v u B r t n : ℝ} (hc : 1 ≤ C) (hn : 2 ≤ n) (hl : 1 ≤ log n)
    (ht : t = 2*n) (bs : B^2 ≤ 484*L^2) (rs : 9*log t ≤ r*B)
    (ls : L^2 ≤ C*t*log t^4) (vs : v ≤ 2*C/t) (us : u ≤ 24*L^2/log t) :
    B^2 ≤ 16000*C*n*log n^4 ∧ 9*log n ≤ r*B ∧
    v ≤ 16000*C/n ∧ v+2*u ≤ 16000*C*n*log n^3 := by
  have np : 0 < n := by linarith
  have cp : 0 < C := by linarith
  have lp : 0 < log n := by linarith
  have lo : log n ≤ log t := Real.log_le_log np (by linarith)
  have hi : log t ≤ 2*log n := by
    rw [ht,Real.log_mul (by norm_num) np.ne']
    linarith [Real.log_le_log (by norm_num : (0:ℝ) < 2) hn]
  have tp : 0 < log t := by linarith
  have up : u ≤ 24*(C*t*log t^3) := by
    apply us.trans
    rw [div_le_iff₀ tp]
    linarith
  rw [ht] at vs
  have ve : v ≤ C/n := vs.trans_eq (by field_simp)
  have ub (k : ℕ) : C*t*log t^k ≤ C*(2*n)*(2*log n)^k := by
    rw [← ht]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ tp.le hi k) (mul_nonneg cp.le (by linarith))
  have v0 : C/n ≤ C*n*log n^3 := by
    exact (div_le_self cp.le (by linarith)).trans
      ((le_mul_of_one_le_right cp.le (by linarith : 1 ≤ n)).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl)))
  refine ⟨?_,by linarith,ve.trans (div_le_div_of_nonneg_right (by linarith) np.le),?_⟩
  · linarith [ub 4,show 0 ≤ C*n*log n^4 by positivity]
  · linarith [ub 3,show 0 ≤ C*n*log n^3 by positivity]

lemma doubled_exp {a b n t : ℝ} (hn : 0 < n) (ht : t = 2*n) (hl : 1 ≤ log t)
    (ha : a ≤ t/72) (hb : 0 ≤ b) (he : b ≤ 3*(2:ℝ)^log t) : a*b*b ≤ n^3 := by
  have tp : 0 < t := by linarith
  have g := exp_cost tp hl (show 8*a ≤ t/9 by linarith) hb he
  rw [ht] at g
  linarith

#print axioms doubled_bounds
#print axioms doubled_exp
end LongRunVariance.Symbol
