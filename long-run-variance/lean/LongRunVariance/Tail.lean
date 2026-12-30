import LongRunVariance.Reduction

open MeasureTheory ProbabilityTheory Filter Real
noncomputable section
namespace LongRunVariance

/-- Beyond B, the exponential envelope with slope at least 2/B
dominates the square and agrees with it at B. -/
lemma square_envelope {B r y : ℝ} (hb : 0 < B) (hr : 2 ≤ r * B) (hy : B ≤ y) :
    y^2 ≤ B^2 * exp (-r*B) * exp (r*y) := by
  have ht : 0 ≤ y/B := div_nonneg (hb.le.trans hy) hb.le
  have he : y/B ≤ exp (y/B-1) := by linarith [add_one_le_exp (y/B-1)]
  have hx : (y/B-1)+(y/B-1) ≤ -r*B + r*y := by
    have H := mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hy)
    field_simp
    linarith
  have hd := mul_le_mul he he ht (exp_pos _).le
  rw [← exp_add,← sq,div_pow] at hd
  rw [mul_assoc,← exp_add,mul_comm]
  exact (div_le_iff₀ (by positivity : 0 < B^2)).mp (hd.trans (exp_le_exp.mpr hx))

lemma clip_error {B r : ℝ} (hb : 0 < B) (hr : 2 ≤ r * B) (x : Path) :
    x 0 * x 0 - clip B 0 x * clip B 0 x ≤ B^2 * exp (-r*B) * exp (r*|x 0|) := by
  rcases le_total B |x 0| with h|h
  · have hh := square_envelope hb hr h
    rw [sq_abs] at hh
    nlinarith [sq_nonneg (clip B 0 x)]
  · have he : clip B 0 x = x 0 := by
      rw [clip,min_eq_right (abs_le.mp h).2,max_eq_right (abs_le.mp h).1]
    rw [he,sub_self]
    positivity

theorem clip_loss {μ : Measure Path} [IsProbabilityMeasure μ]
    (ha : Admissible μ (fun i x => x i)) (hs : SignSymmetric μ)
    {B r : ℝ} (hb : 0 < B) (hl : ∃ k : ℤ, B = k + 1/2) (hr : 2 ≤ r * B)
    (hi : Integrable (fun x : Path => exp (r * |x 0|)) μ) :
    Var[fun x : Path => x 0; μ] - Var[fun x : Path => x 0; μ.map (cut B)] ≤
      B^2 * exp (-r*B) * ∫ x, exp (r*|x 0|) ∂μ := by
  haveI : IsProbabilityMeasure (μ.map (cut B)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_cut B).aemeasurable).mpr inferInstance
  have h := cut_admissible ha hs hb.le hl
  have hi' := (h.integrable_mul 0 0).comp_measurable (measurable_cut B)
  have hc := integral_mono ((ha.integrable_mul 0 0).sub hi')
    (hi.const_mul (B^2 * exp (-r*B))) (clip_error hb hr)
  rw [ha.variance_zero,h.variance_zero,
    integral_map (measurable_cut B).aemeasurable (h.integrable_mul 0 0).aestronglyMeasurable]
  change (∫ x, x 0 * x 0 - (cut B x 0 * cut B x 0) ∂μ) ≤
    ∫ x, B^2 * exp (-r*B) * exp (r * |x 0|) ∂μ at hc
  rw [integral_sub (ha.integrable_mul 0 0) (show Integrable (fun x => cut B x 0 * cut B x 0) μ from hi'),integral_const_mul] at hc
  exact hc

/-- The unclipped law needs only its first two block variances. -/
theorem rate_of_two {μ : Measure Path} [IsProbabilityMeasure μ]
    (ha : Admissible μ (fun i x => x i)) {v p : ℝ}
    (h1 : Var[fun x : Path => x 0; μ] = v + 2*p)
    (h2 : (∫ x, pairSq x ∂μ) = 2*v + 2*p) :
    HasRate μ (fun i x => x i) v := by
  obtain ⟨u,hu⟩ : ∃ u, HasRate μ (fun i x => x i) u := ⟨_,ha.hasRate⟩
  have he : u = v := by linarith [pair_rate ha hu]
  rwa [← he]

#print axioms clip_loss
#print axioms rate_of_two
end LongRunVariance
