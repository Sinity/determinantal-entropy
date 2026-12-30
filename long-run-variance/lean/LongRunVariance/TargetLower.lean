import LongRunVariance.DensityLower

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real

def lowerTarget := (1/96:ℝ)^47*(2*π)/atomMass (1/24)

theorem lowerTarget_pos : 0 < lowerTarget := by
  have g := atom_mass_pos (by norm_num : (0:ℝ)<1/24)
  unfold lowerTarget
  positivity

theorem target_lower {t : ℝ} (h : |t| < 1) :
    lowerTarget*(1-|t|)^47 ≤ (targetWave (1/24) (angle t)).re := by
  let δ := (1-|t|)/96
  have a : (0:ℝ) < 1/24 := by norm_num
  have d : 0 < δ := by unfold δ; linarith
  have u : 4*δ ≤ 1/24 := by unfold δ; linarith [abs_nonneg t]
  have p := density_lower a d u (by linarith [Real.two_le_pi])
    (s := t) (by unfold δ; linarith)
  rw [← angle_twice,density_double a,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero] at p
  rw [lowerTarget,div_mul_eq_mul_div,div_le_iff₀ (atom_mass_pos a),mul_comm _ (atomMass _)]
  apply le_trans _ p
  rw [show δ = 1/96*(1-|t|) by unfold δ; ring,mul_pow]
  exact le_of_eq (by ring)

theorem target_inside {t : ℝ} (h : |t| < 1) : 0 < (targetWave (1/24) (angle t)).re :=
  lt_of_lt_of_le (mul_pos lowerTarget_pos (pow_pos (sub_pos.mpr h) _)) (target_lower h)

#print axioms target_lower
#print axioms target_inside
end
end LongRunVariance.Symbol.Propagation
