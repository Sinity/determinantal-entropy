import LongRunVariance.ThickBase
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Set

lemma gauge_deriv {ε : ℝ} (h : 0 < ε) (x : ℝ) :
    HasDerivAt (gauge ε) (deriv (thick ε) x * ((47:ℕ):ℝ)⁻¹ * (gauge ε x / thick ε x)) x := by
  have p := (thick_pos h x).ne'
  have d := ((thick_smooth ε).differentiable (by norm_num) x).hasDerivAt.rpow_const
    (p := ((47:ℕ):ℝ)⁻¹) (Or.inl p)
  rw [Real.rpow_sub_one p] at d
  exact d

theorem gauge_lip {ε : ℝ} (h : 0 < ε) (x y : ℝ) :
    |gauge ε y - gauge ε x| ≤ weightConst * |y-x| := by
  have b (z : ℝ) (_ : z ∈ univ) :
      ‖deriv (thick ε) z * ((47:ℕ):ℝ)⁻¹ * (gauge ε z / thick ε z)‖ ≤ weightConst := by
    have a := thick_weight h (m := 0) (by decide) z
    rw [pow_one,iteratedDeriv_succ,iteratedDeriv_zero] at a
    have p := thick_pos h z
    have g := gauge_pos h z
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < ((47:ℕ):ℝ)⁻¹),
      abs_of_pos (div_pos g p),← mul_div_assoc,div_le_iff₀ p,mul_right_comm,mul_comm _ (gauge ε z)]
    exact (mul_le_of_le_one_right (mul_nonneg g.le (abs_nonneg _)) (by norm_num)).trans a
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (gauge_deriv h z).hasDerivWithinAt) b (convex_univ)
    (mem_univ x) (mem_univ y)

#print axioms gauge_lip
end
end LongRunVariance.Symbol.Propagation
