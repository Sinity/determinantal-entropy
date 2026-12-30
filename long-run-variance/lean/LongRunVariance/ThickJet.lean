import LongRunVariance.JetTower

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real

def thickWave (R x : ℝ) : ℂ := thick (1/R^8) x

theorem thick_jet {R : ℝ} (p : 0 < R) (x : ℝ) :
    JetCap 42 x (gauge (1/R^8) x) ((1+weightConst)*gauge (1/R^8) x^47) (thickWave R) := by
  obtain ⟨g,e⟩ := complex_tower (thick_smooth (1/R^8))
  have a : 0 < 1/R^8 := by positivity
  have b := thick_pos a x
  rw [gauge_pow a]
  refine ⟨g,mul_nonneg (add_nonneg zero_le_one weightConst_pos.le) b.le,?_⟩
  intro i hi
  unfold thickWave
  rw [e i hi,Complex.norm_real,Real.norm_eq_abs]
  cases i with
  | zero =>
    rw [pow_zero,one_mul,iteratedDeriv_zero,abs_of_pos b]
    exact le_mul_of_one_le_left b.le (le_add_of_nonneg_right weightConst_pos.le)
  | succ i =>
    exact (thick_weight a (m := i) (by omega) x).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) b.le)

#print axioms thick_jet
end
end LongRunVariance.Symbol.Propagation
