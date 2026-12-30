import LongRunVariance.LogLocal

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real MeasureTheory

lemma log_thick_upper {R : ℝ} (hr : 1 ≤ R) (x : ℝ) :
    logBase (1/R^8) x ≤ 1/R := by
  have p := zero_lt_one.trans_le hr
  apply (log_le_sub_one_of_pos (thick_pos (by positivity : 0 < 1/R^8) x)).trans
  unfold thick
  have g : 1/R^8 ≤ 1/R := one_div_le_one_div_of_le p (le_self_pow₀ hr (by decide))
  linarith [(base_range x).2]

lemma logDraw_zero {R : ℝ} (hr : 1 ≤ R) : ‖logDraw R 0 0 0‖ ≤ 1/R := by
  have p := zero_lt_one.trans_le hr
  have a : 0 ≤ logBase (1/R^8) 0 :=
    log_nonneg (by rw [thick,base_zero]; exact le_add_of_nonneg_right (by positivity))
  rw [logDraw,zero_div,zero_add,iteratedDeriv_zero,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg a]
  exact log_thick_upper hr 0

lemma gauge_upper {R : ℝ} (hr : 1 ≤ R) (x : ℝ) : gauge (1/R^8) x ≤ 2 := by
  have p := zero_lt_one.trans_le hr
  have a : 1/R^8 ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ hr)
  apply le_of_pow_le_pow_left₀ (by decide : (47:ℕ) ≠ 0) (by norm_num : (0:ℝ) ≤ 2)
  rw [gauge_pow (by positivity),thick]
  exact (add_le_add (base_range x).2 a).trans (by norm_num)

def LogApprox (n : ℕ) (K : ℝ) := 0 ≤ K ∧ ∀ R : ℝ, 1 ≤ R → ∀ z : ℂ, ‖z‖ ≤ 2 →
  ∀ x : ℝ, ‖logSmooth R z n x - logDraw R n x 0‖ ≤ K/(R*gauge (1/R^8) x^(n+1))

theorem log_approx (n : ℕ) (hn : n < 46) : ∃ K : ℝ, LogApprox n K := by
  obtain ⟨C,c⟩ := log_bound n hn
  refine ⟨(∫ v, logMoment 2 n v)*C,mul_nonneg (integral_nonneg (logMoment_nonneg _ _)) c.1,?_⟩
  intro R hr z hz x
  rw [mul_div_assoc]
  exact log_error hr hn c hz x

#print axioms log_approx
end
end LongRunVariance.Symbol.Propagation
