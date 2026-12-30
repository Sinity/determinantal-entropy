import LongRunVariance.ExceptionRate
namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real

lemma broad_exponent {t m N R T L : ℝ} (ht : 0 < t) (hm : m ≤ t)
    (hn : 1 ≤ N) (hr : 0 < R) (hT : T = 100000*R*N) (hl : L^2 = t*T^2) :
    -(400*N*R)/(2*R)+(m*N/L^2)*(400*N*R)^2/2 ≤ -(100*N) := by
  have hp : 0 < N := by linarith
  apply le_trans (b := -(400*N*R)/(2*R)+(t*N/L^2)*(400*N*R)^2/2)
  · gcongr
  rw [hl,hT]
  field_simp
  <;> nlinarith

theorem broad_tails {t m N R T L : ℝ} (ht : 0 < t) (hm : m ≤ t)
    (hn : 1 ≤ N) (he : N = log t) (hr : 0 < R)
    (hT : T = 100000*R*N) (hl : L^2 = t*T^2) :
    exp (-(400*N*R)/(2*R)+(m*N/L^2)*(400*N*R)^2/2) ≤ (t^100)⁻¹ ∧
    exp (-(T/(2*R))+1/2) ≤ (t^100)⁻¹ ∧ exp (-(T/(4*R))) ≤ (t^100)⁻¹ := by
  have e : exp (-(100*N)) = (t^100)⁻¹ := by
    rw [exp_neg,he,show (100:ℝ) = ((100:ℕ):ℝ) by norm_num,exp_natCast_mul,exp_log ht]
  rw [← e,exp_le_exp,exp_le_exp,exp_le_exp]
  refine ⟨broad_exponent ht hm hn hr hT hl,?_,?_⟩
  · rw [hT,show 100000*R*N/(2*R) = 50000*N by field_simp <;> ring]
    linarith
  · rw [hT,show 100000*R*N/(4*R) = 25000*N by field_simp <;> ring]
    linarith

#print axioms broad_tails
end
end LongRunVariance.Symbol.Propagation
