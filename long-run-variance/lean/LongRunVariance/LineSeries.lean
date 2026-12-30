import LongRunVariance.LineMoments

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real

lemma angle_character (j : ℤ) (x : ℝ) :
    AddCircle.fourier j (angle x) = phase (x*((j:ℝ)/2)) := by
  rw [angle,phase,AddCircle.fourier_coe_apply]
  have p : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  congr 1
  field_simp
  <;> ring

namespace LineBound
variable {n : ℕ} {R B : ℝ} (h : LineBound n R B)

lemma wider {θ : ℝ} (p : 0 < R) (hθ : |θ| ≤ 1/R) : |θ| ≤ 2/R :=
  hθ.trans (div_le_div_of_nonneg_right (by norm_num) p.le)

theorem recover {θ : ℝ} (hθ : |θ| ≤ 1/R) :
    series (twist θ (onOdd (stepMass h.scale.large n))) =
      symbolWave h.scale.large n (wider h.scale.rpos hθ) := by
  have g := h.finite hθ
  have e := funext (twist_coeff h.scale.large n (wider h.scale.rpos hθ))
  rw [e] at g ⊢
  exact series_unique _ g

theorem strip : Strip (onOdd (stepMass h.scale.large n)) R B := by
  intro θ hθ
  refine ⟨h.finite hθ,fun x => ?_⟩
  rw [h.recover hθ]
  exact ((symbolWave _ _ _).norm_coe_le_norm x).trans (h.wave _)

lemma evaluate {θ : ℝ} (hθ : |θ| ≤ 1/R) (x : ℝ) :
    series (twist θ (onOdd (stepMass h.scale.large n))) (angle x) =
      stepSymbol n R (x-θ*Complex.I) := by
  rw [h.recover hθ,angle,symbol_lift,symbolLine]
  have p : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  rw [mul_div_cancel₀ _ (by exact mul_ne_zero (by norm_num) p : (4:ℂ)*π ≠ 0)]

theorem eval_shift {θ : ℝ} (hθ : |θ| ≤ 1/R) (x : ℝ) :
    (∑' j, twist θ (onOdd (stepMass h.scale.large n)) j * phase (x*((j:ℝ)/2))) =
      stepSymbol n R (x-θ*Complex.I) := by
  rw [← h.evaluate hθ x,eval_series (h.finite hθ)]
  simp_rw [angle_character]

#print axioms recover
#print axioms strip
#print axioms eval_shift
end LineBound
end
end LongRunVariance.Symbol.Propagation
