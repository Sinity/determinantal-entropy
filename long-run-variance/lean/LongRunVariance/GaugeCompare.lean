import LongRunVariance.GaugeLipschitz

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Set

lemma gauge_floor {R : ℝ} (hr : 1 ≤ R) (x : ℝ) :
    1 ≤ R*gauge (1/R^8) x := by
  have p := zero_lt_one.trans_le hr
  have e : 0 < 1/R^8 := by positivity
  have q := gauge_pos e x
  apply le_of_pow_le_pow_left₀ (by decide : (47:ℕ) ≠ 0) (mul_nonneg p.le q.le)
  rw [one_pow,mul_pow,gauge_pow e,thick]
  calc
    _ = R^8*(1/R^8) := by field_simp
    _ ≤ _ := mul_le_mul (pow_le_pow_right₀ hr (by decide)) (le_add_of_nonneg_left (base_range x).1)
      e.le (pow_nonneg p.le _)

theorem gauge_compare {R : ℝ} (hr : 1 ≤ R) {x y z : ℝ} (hz : z ∈ uIcc x y) :
    gauge (1/R^8) x ≤ (1+weightConst*(R*|y-x|))*gauge (1/R^8) z := by
  have p := zero_lt_one.trans_le hr
  have e : 0 < 1/R^8 := by positivity
  have a : |x-z| ≤ |y-x| := by
    rw [abs_sub_comm y x]
    simpa only [Real.dist_eq] using Real.dist_left_le_of_mem_uIcc hz
  have b := (le_abs_self _).trans ((gauge_lip e z x).trans
    (mul_le_mul_of_nonneg_left a weightConst_pos.le))
  have g := le_mul_of_one_le_right (mul_nonneg weightConst_pos.le (abs_nonneg (y-x)))
    (gauge_floor hr z)
  rw [add_mul,one_mul,← sub_le_iff_le_add']
  exact b.trans (g.trans_eq (by ring))

#print axioms gauge_floor
#print axioms gauge_compare
end
end LongRunVariance.Symbol.Propagation
