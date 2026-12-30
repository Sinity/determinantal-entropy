import LongRunVariance.LogUniform

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real

def centered (R : ℝ) (z : ℂ) := analyticLog R z - analyticLog R 0

theorem center_local : ∃ K : ℝ, 0 ≤ K ∧ ∀ R : ℝ, 1 ≤ R → ∀ z : ℂ,
    ‖(R:ℂ)*z‖ ≤ 2 → ‖centered R z‖ ≤ K/R^2 := by
  obtain ⟨K,k,h⟩ := log_local
  refine ⟨K+K,add_nonneg k k,fun R hr z hz => ?_⟩
  rw [centered,analyticLog,analyticLog,mul_zero,add_div]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (logDraw R 0 0 0) _).trans
    (add_le_add (h R hr _ hz) (by rw [norm_sub_rev]; exact h R hr 0 (by simp)))

theorem center_value : ∃ K : ℝ, 0 ≤ K ∧ ∀ R : ℝ, 1 ≤ R → ‖analyticLog R 0‖ ≤ K/R := by
  obtain ⟨K,k,h⟩ := log_local
  refine ⟨K+1,by linarith,fun R hr => ?_⟩
  have p := zero_lt_one.trans_le hr
  rw [analyticLog,mul_zero,add_div]
  apply (norm_le_norm_sub_add _ (logDraw R 0 0 0)).trans
  exact add_le_add ((h R hr 0 (by simp)).trans
    (div_le_div_of_nonneg_left k p (le_self_pow₀ hr (by decide)))) (logDraw_zero hr)

#print axioms center_local
#print axioms center_value
end
end LongRunVariance.Symbol.Propagation
