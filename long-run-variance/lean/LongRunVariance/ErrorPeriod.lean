import LongRunVariance.ErrorJet

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Function

lemma base_period (x : ℝ) : baseValue (x+2*π) = baseValue x := by
  rw [baseValue,baseValue,angleJet_period (by decide : 0 ≤ 46)]

lemma average_period {n : ℕ} (R : ℝ) (z : Fin n → ℂ) :
    Periodic (averageError R z) (2*π) := by
  intro x
  simp only [averageError,Pi.sub_apply,JetCap.average,logDifference,logSmooth_period R _ 0 x,
    logBase,thick,base_period]

lemma error_period {n : ℕ} (R : ℝ) (z : Fin n → ℂ) :
    Periodic (smoothError R z) (2*π) := by
  intro x
  simp only [smoothError,Pi.mul_apply,thickWave,thick,base_period,average_period R z x]

lemma cancel_gauge {B a r : ℝ} (p : 0 < r) (q : r ≤ 2) (b : 0 ≤ B)
    {i : ℕ} (hi : i ≤ 42) (h : r^i*a ≤ B*r^46) : a ≤ B*2^46 := by
  apply le_of_mul_le_mul_left _ (pow_pos p i)
  apply h.trans
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ b
  conv_lhs => rw [← pow_mul_pow_sub r (show i ≤ 46 by omega)]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ p.le q _).trans
    (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))) (pow_nonneg p.le _)

theorem error_uniform : ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ), 0 < (n:ℝ) →
    ∀ R : ℝ, 1 ≤ R → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ 2) →
    ContDiff ℝ 42 (smoothError R z) ∧
      ∀ i ≤ 42, ∀ x : ℝ, ‖iteratedDeriv i (smoothError R z) x‖ ≤ K/R := by
  obtain ⟨C,c,g⟩ := error_jet
  refine ⟨C*2^46,by positivity,?_⟩
  intro n hn R hr z hz
  have p := zero_lt_one.trans_le hr
  refine ⟨(g n hn R hr z hz 0).smooth,?_⟩
  intro i hi x
  rw [← div_mul_eq_mul_div]
  exact cancel_gauge (gauge_pos (by positivity) x) (gauge_upper hr x)
    (div_nonneg c p.le) hi ((g n hn R hr z hz x).bound i hi)

#print axioms error_uniform
#print axioms error_period
end
end LongRunVariance.Symbol.Propagation
