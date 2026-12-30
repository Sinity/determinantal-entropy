import LongRunVariance.LogJet

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real

def averageError {n : ℕ} (R : ℝ) (z : Fin n → ℂ) :=
  JetCap.average (fun i => logDifference R (z i)) - (fun _ => analyticLog R 0)

theorem average_jet : ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ), 0 < (n:ℝ) →
    ∀ R : ℝ, 1 ≤ R → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ 2) → ∀ x : ℝ,
      JetCap 42 x (gauge (1/R^8) x) (K/(R*gauge (1/R^8) x)) (averageError R z) := by
  obtain ⟨A,a,b⟩ := log_jet
  obtain ⟨D,d,g⟩ := center_value
  refine ⟨A+2*D,by positivity,?_⟩
  intro n hn R hr z hz x
  have p := zero_lt_one.trans_le hr
  have q := gauge_pos (by positivity : 0 < 1/R^8) x
  have e := JetCap.mean hn (fun i => b R hr (z i) (hz i) x) q.le (by positivity)
  have f := e.sub (JetCap.constant _ (g R hr)) q.le
  apply f.mono
  rw [add_div]
  apply add_le_add le_rfl
  rw [div_le_div_iff₀ p (mul_pos p q)]
  have w := mul_le_mul_of_nonneg_left (gauge_upper hr x) (mul_nonneg d p.le)
  linarith

#print axioms average_jet
end
end LongRunVariance.Symbol.Propagation
