import LongRunVariance.DrawDensity

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real MeasureTheory
variable {a : ℝ}

lemma draw_nonneg (ha : 0 < a) (d : ℝ) (f : Wave) (h : ∀ x, 0 ≤ (f x).re) (x : Torus) :
    0 ≤ (draw ha d f x).re := by
  change 0 ≤ Complex.reCLM (∫ u in (0:ℝ)..a, drawTerm d f x u)
  rw [← Complex.reCLM.intervalIntegral_comp_comm ((draw_continuous d f x).intervalIntegrable _ _)]
  apply intervalIntegral.integral_nonneg ha.le
  intro u _
  change 0 ≤ (drawTerm d f x u).re
  simp only [drawTerm,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact mul_nonneg (exp_pos _).le (h _)

lemma repeat_nonneg (ha : 0 < a) (m : ℕ) (f : Wave) (h : ∀ x, 0 ≤ (f x).re) :
    ∀ x, 0 ≤ ((drawPair ha ^ m) f x).re := by
  induction m with
  | zero => rw [pow_zero]; exact h
  | succ m ih =>
    rw [pow_succ']
    change ∀ x, 0 ≤ (draw ha (-1) (draw ha 1 ((drawPair ha ^ m) f)) x).re
    exact draw_nonneg ha (-1) (draw ha 1 ((drawPair ha ^ m) f)) (draw_nonneg ha 1 ((drawPair ha ^ m) f) ih)

lemma mean_real (f : Wave) :
    (coeff 0 f).re = ∫ x, (f x).re ∂AddCircle.haarAddCircle := by
  change (AddCircle.fourierCoeff f 0).re = _
  rw [AddCircle.fourierCoeff]
  simp only [neg_zero,AddCircle.fourier_zero,one_smul]
  exact (Complex.reCLM.integral_comp_comm (f.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))).symm

theorem density_nonneg (ha : 0 < a) (x : Torus) : 0 ≤ (densityWave a x).re := by
  by_contra! h
  let f : Wave := ⟨fun y => (max 0 (-(densityWave a y).re) : ℝ),by fun_prop⟩
  have pos (y) : 0 ≤ (f y).re := le_max_left _ _
  have g := repeat_nonneg ha 24 f pos 0
  rw [density_identity ha,mean_real] at g
  let q (y) := -((f*densityWave a) y).re
  have qc : Continuous q := by unfold q; fun_prop
  have qi : Integrable q AddCircle.haarAddCircle :=
    qc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e (y) : q y = -(max 0 (-(densityWave a y).re)*(densityWave a y).re) := by
    simp [q,f]
  have qp : 0 ≤ q := by
    intro y
    rw [Pi.zero_apply,e]
    rcases le_total 0 (-(densityWave a y).re) with p|p
    · rw [max_eq_right p]; nlinarith
    · rw [max_eq_left p]; simp
  have qx : q x ≠ 0 := by
    rw [e,max_eq_right (by linarith : 0 ≤ -(densityWave a x).re)]
    exact neg_ne_zero.mpr (mul_ne_zero (neg_ne_zero.mpr h.ne) h.ne)
  have b := integral_pos_of_integrable_nonneg_ne_zero qc qi qp qx
  unfold q at b
  rw [integral_neg] at b
  linarith

#print axioms density_nonneg
end
end LongRunVariance.Symbol.Propagation
