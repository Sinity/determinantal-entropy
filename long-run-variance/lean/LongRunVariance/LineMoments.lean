import LongRunVariance.LineBound

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real

lemma geometric_moments {a : ℝ} (ha : 0 < a) (m : ℕ) :
    Summable (fun j : ℤ => |(j:ℝ)|^m * exp (-|(j:ℝ)| *a)) := by
  have g := summable_pow_mul_geometric_of_norm_lt_one m (r := exp (-a))
    (by rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_lt_one_iff]; linarith)
  apply summable_int_iff_summable_nat_and_neg.mpr
  constructor <;> simpa only [Int.cast_neg,Int.cast_natCast,abs_neg,Nat.abs_cast,
    ← exp_nat_mul,mul_neg,neg_mul] using g

namespace LineBound
variable {n : ℕ} {R B : ℝ} (h : LineBound n R B)

lemma tilt_bound {θ : ℝ} (hθ : |θ| ≤ 1/R) (j : ℤ) :
    ‖twist θ (onOdd (stepMass h.scale.large n)) j‖ ≤ B*exp (-|(j:ℝ)| *(1/(2*R))) := by
  rw [twist,norm_mul,Complex.norm_real,Real.norm_eq_abs,factor,abs_of_pos (exp_pos _)]
  apply (mul_le_mul_of_nonneg_left (h.decay j) (exp_pos _).le).trans
  rw [mul_left_comm,← exp_add]
  apply mul_le_mul_of_nonneg_left _ h.positive
  apply exp_le_exp.mpr
  have b := (le_abs_self (θ*((j:ℝ)/2))).trans
    ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right hθ (abs_nonneg _)))
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at b
  apply (add_le_add_left b _).trans_eq
  ring

lemma moments {θ : ℝ} (hθ : |θ| ≤ 1/R) (m : ℕ) :
    Summable (fun j : ℤ => |(j:ℝ)|^m*‖twist θ (onOdd (stepMass h.scale.large n)) j‖) := by
  have p := h.scale.rpos
  apply Summable.of_nonneg_of_le (fun j => by positivity) _
    ((geometric_moments (by positivity : 0 < 1/(2*R)) m).mul_left B)
  intro j
  rw [mul_left_comm B]
  exact mul_le_mul_of_nonneg_left (h.tilt_bound hθ j) (by positivity)

lemma finite {θ : ℝ} (hθ : |θ| ≤ 1/R) :
    Summable (twist θ (onOdd (stepMass h.scale.large n))) := by
  apply Summable.of_norm
  simpa using h.moments hθ 0

#print axioms moments
end LineBound
end
end LongRunVariance.Symbol.Propagation
