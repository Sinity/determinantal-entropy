import LongRunVariance.LogCenter

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real

lemma logSmooth_upper {K R : ℝ} (h : LogApprox 0 K) (hr : 1 ≤ R)
    {w : ℂ} (hw : ‖w‖ ≤ 2) (x : ℝ) : (logSmooth R w 0 x).re ≤ K+1 := by
  have g := (Complex.re_le_norm _).trans (h.2 R hr w hw x)
  rw [Complex.sub_re,logDraw,zero_div,add_zero,iteratedDeriv_zero,Complex.ofReal_re,pow_one] at g
  have u := div_le_self h.1 (gauge_floor hr x)
  linarith [log_thick_upper hr x,(div_le_one (zero_lt_one.trans_le hr)).mpr hr]

theorem center_strip : ∃ K : ℝ, 0 ≤ K ∧ ∀ R : ℝ, 1 ≤ R → ∀ z : ℂ,
    |z.im| ≤ 2/R → (centered R z).re ≤ K := by
  obtain ⟨C,c⟩ := log_approx 0 (by decide)
  obtain ⟨D,d,g⟩ := center_value
  refine ⟨C+1+D,add_nonneg (add_nonneg c.1 zero_le_one) d,?_⟩
  intro R hr z hz
  have p := zero_lt_one.trans_le hr
  have u : ‖(R:ℂ)*(z.im*Complex.I)‖ ≤ 2 := by
    rw [norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos p,mul_comm]
    exact (le_div_iff₀ p).mp hz
  have a := logSmooth_upper c hr u z.re
  rw [← log_translate p,Complex.re_add_im] at a
  have b := (Complex.abs_re_le_norm _).trans ((g R hr).trans (div_le_self d hr))
  rw [centered,Complex.sub_re]
  linarith [(abs_le.mp b).1]

#print axioms center_strip
end
end LongRunVariance.Symbol.Propagation
