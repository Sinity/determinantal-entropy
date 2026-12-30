import LongRunVariance.HalfBroad

namespace LongRunVariance.Symbol
noncomputable section
open Real Filter

lemma insertion_price {t T : ℝ} (ht : 1 ≤ t) (hc : 1/smallC ≤ t) (hp : 0 < T)
    (hu : T ≤ t^3) :
    log (T/((1/(t*T^2))*smallC)) ≤ 20*log t := by
  have p := smallC_pos
  have q : 0 < t := by linarith
  have e : T/((1/(t*T^2))*smallC) = T^3*t*(1/smallC) := by field_simp
  rw [e]
  apply le_trans (b := log (t^20))
  · apply log_le_log (by positivity)
    apply le_trans (b := (t^3)^3*t*t)
    · gcongr
    · rw [← pow_mul,← pow_succ,← pow_succ]
      exact pow_le_pow_right₀ ht (by decide)
  · rw [log_pow]
    norm_num

theorem eventual_insertion_price :
    ∀ᶠ t : ℕ in atTop, let N := log t; let R := 100*N; let T := 100000*R*N;
                       log (T/((1/((t:ℝ)*T^2))*smallC)) ≤ 20*N := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (max 10000000 (1/smallC))),
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 1)] with t h hn
  change max 10000000 (1/smallC) ≤ (t:ℝ) at h
  change 1 ≤ log t at hn
  obtain ⟨a,b⟩ := max_le_iff.mp h
  have hp : 0 < log t := by linarith
  have p : 0 ≤ (t:ℝ) := by positivity
  apply insertion_price (by linarith) b (by positivity)
  rw [show 100000*(100*log t)*log t = 10000000*(log t)^2 by ring,pow_succ' (t:ℝ) 2]
  exact mul_le_mul a (pow_le_pow_left₀ hp.le (log_le_self p) _) (sq_nonneg _) p

#print axioms eventual_insertion_price
end
end LongRunVariance.Symbol
