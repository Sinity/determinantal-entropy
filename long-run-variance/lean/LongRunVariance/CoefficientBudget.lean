import LongRunVariance.ShiftBound

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real

lemma power_trade {w c u x : ℝ} (hw : 0 < w) (hc : 0 < c) (hx : 0 ≤ x)
    (bound : w^42*x ≤ u) : x ≤ c/w^48 + (u^8/c^7) := by
  by_cases a : x ≤ c/w^48
  · exact a.trans (le_add_of_nonneg_right (by positivity))
  apply le_trans (b := u^8/c^7) _ (le_add_of_nonneg_left (by positivity))
  rw [le_div_iff₀ (by positivity)]
  have b := (div_lt_iff₀ (by positivity : 0 < w^48)).mp (not_le.mp a)
  calc
    x*c^7 ≤ x*(x*w^48)^7 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le b.le _) hx
    _ = (w^42*x)^8 := by ring
    _ ≤ u^8 := pow_le_pow_left₀ (by positivity) bound _

def freqSize (j : ℤ) := max 1 |(j:ℝ)|

lemma freq_pos (j : ℤ) : 0 < freqSize j := lt_of_lt_of_le zero_lt_one (le_max_left _ _)

lemma coeff_trade {R c K : ℝ} {F E H : Wave} (hr : 0 < R) (hc : 0 < c)
    (j : ℤ) (target : c/(freqSize j)^48 ≤ (coeff j F).re)
    (err : (freqSize j)^42*‖coeff j E‖ ≤ K/R) (tail : ‖H‖ ≤ K/R^8) :
    -((K+K^8/c^7)/R^8) ≤ (coeff j (F+E+H)).re := by
  have a := power_trade (freq_pos j) hc (norm_nonneg _) err
  rw [div_pow,div_right_comm] at a
  have b := (coeff_norm H j).trans tail
  rw [map_add,map_add,Complex.add_re,Complex.add_re,add_div]
  linarith [Complex.abs_re_le_norm (coeff j E),Complex.abs_re_le_norm (coeff j H),
    neg_le_abs (coeff j E).re,neg_le_abs (coeff j H).re]

#print axioms coeff_trade
end
end LongRunVariance.Symbol.Propagation
