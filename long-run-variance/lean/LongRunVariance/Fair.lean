import LongRunVariance.Scale
import LongRunVariance.Exponent
import LongRunVariance.Compact
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi

open MeasureTheory ProbabilityTheory Filter Topology
noncomputable section
namespace LongRunVariance

theorem nonempty_rates {B : ℝ} (hb : 1/2 ≤ B) : (rates B).Nonempty := by
  classical
  let p : unitInterval := ⟨1/2, by constructor <;> norm_num⟩
  let ν := bernoulliMeasure (1/2 : ℝ) (-1/2) p
  let μ : Measure Path := Measure.infinitePi (fun _ : ℤ => ν)
  haveI : IsProbabilityMeasure ν := by unfold ν; infer_instance
  haveI : IsProbabilityMeasure μ := by unfold μ; infer_instance
  have he (i : ℤ) : μ.map (fun x => x i) = ν :=
    Measure.infinitePi_map_eval (fun _ : ℤ => ν) i
  have ho (i : ℤ) : ∀ᵐ w ∂μ, w i = 1/2 ∨ w i = -1/2 := by
    have H : ∀ᵐ y ∂μ.map (fun x => x i), y = 1/2 ∨ y = -1/2 := by
      rw [he,ae_iff]
      unfold ν
      rw [bernoulliMeasure_apply p (by measurability)]
      simp
    exact ae_of_ae_map (measurable_pi_apply i).aemeasurable H
  have hB (i : ℤ) : ∀ᵐ w ∂μ, |w i| ≤ B := by
    filter_upwards [ho i] with w hw
    rcases hw with e|e <;> rw [e,abs_le] <;> constructor <;> linarith
  have hi : iIndepFun (fun i : ℤ => fun w : Path => w i) μ :=
    iIndepFun_infinitePi (P := fun _ : ℤ => ν) (X := fun _ x => x) (fun _ => measurable_id)
  have h : Admissible μ (fun i w => w i) := by
    refine ⟨fun i => measurable_pi_apply _, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      filter_upwards [ho i] with w hw
      rcases hw with e|e
      · exact ⟨0,by norm_num [e]⟩
      · exact ⟨-1,by norm_num [e]⟩
    · intro i
      exact MemLp.of_bound (measurable_pi_apply i).aestronglyMeasurable B
        (by simpa only [Real.norm_eq_abs] using hB i)
    · intro i
      have h0 := integral_map (μ := μ) (measurable_pi_apply i).aemeasurable
        (show AEStronglyMeasurable (fun x : ℝ => x) (μ.map (fun w => w i)) from
          measurable_id.aestronglyMeasurable)
      rw [he] at h0
      rw [← h0]
      unfold ν
      rw [integral_bernoulliMeasure]
      norm_num [p]
    · intro k
      have hj := hi.precomp (g := fun i : ℤ => i+k) (fun _ _ h => add_right_cancel h)
      have hm := hj.map_fun_eq_infinitePi_map (fun i => measurable_pi_apply _)
      change μ.map (fun ω i => ω (i+k)) = μ.map id
      rw [Measure.map_id]
      simp only [he] at hm
      exact hm
    · intro s t hst
      apply hi.indepFun_set s t _ (fun i => measurable_pi_apply _)
      exact Set.disjoint_left.mpr fun i hs ht => by simpa using hst i hs i ht
  exact ⟨_,μ,inferInstance,h,hB 0,h.hasRate⟩

theorem minimum {B : ℝ} (hb : 1/2 ≤ B) : IsLeast (rates B) (m B) :=
  attained (by linarith) (nonempty_rates hb)

#print axioms minimum
end LongRunVariance
