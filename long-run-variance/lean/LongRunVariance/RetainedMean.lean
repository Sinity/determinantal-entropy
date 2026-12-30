import LongRunVariance.TestSplit

namespace LongRunVariance.Symbol
noncomputable section
open Real MeasureTheory

def weightAt (x t : ℝ) := bump x t / smooth x

lemma weightAt_int (x : ℝ) : Integrable (weightAt x) := (bump_int _).div_const _
lemma weightAt_nonneg (x t : ℝ) : 0 ≤ weightAt x t := div_nonneg (exp_pos _).le (smooth_pos _).le

lemma integral_weightAt (x K : ℝ) :
    (∫ t in retainedSet K, weightAt x t) = retained x 0 K := by
  simp [weightAt,retained,shiftedBump,integral_div]

lemma weightAt_le (x K : ℝ) : (∫ t in retainedSet K, weightAt x t) ≤ 1 := by
  rw [integral_weightAt]
  simpa using retained_le x 0 K

lemma mean_close (x K : ℝ) {ε : ℝ} (he : 0 ≤ ε) {f : ℝ → ℂ}
    (cont : Continuous f) (h : ∀ t ∈ retainedSet K, ‖f t - (weightAt x t:ℂ)‖ ≤ ε*weightAt x t) :
    ‖(∫ t in retainedSet K, f t) - 1‖ ≤ ε + discardC*exp (-K) := by
  let μ := volume.restrict (retainedSet K)
  let g (t : ℝ) := (weightAt x t:ℂ)
  have ig : Integrable g μ := (weightAt_int x).ofReal.integrableOn
  have b : ∀ᵐ t ∂μ, ‖f t-g t‖ ≤ ε*weightAt x t :=
    (ae_restrict_mem (retained_meas K)).mono h
  have ie : Integrable (fun t => ε*weightAt x t) μ :=
    ((weightAt_int x).const_mul ε).integrableOn
  have diff : Integrable (fun t => f t-g t) μ :=
    ie.mono' (cont.aestronglyMeasurable.sub ig.aestronglyMeasurable) b
  have ip : Integrable f μ := by
    change Integrable (f-g) μ at diff
    simpa only [sub_add_cancel] using diff.add ig
  have le := norm_integral_le_of_norm_le ie b
  rw [integral_sub ip ig,integral_const_mul] at le
  have a : ‖(∫ t, f t ∂μ) - ∫ t, g t ∂μ‖ ≤ ε :=
    le.trans (mul_le_of_le_one_right he (weightAt_le x K))
  have c : ‖(∫ t, g t ∂μ) - 1‖ ≤ discardC*exp (-K) := by
    unfold g μ
    rw [integral_complex_ofReal,integral_weightAt,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs]
    exact retained_mass x K
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add a c)

#print axioms mean_close
end
end LongRunVariance.Symbol
