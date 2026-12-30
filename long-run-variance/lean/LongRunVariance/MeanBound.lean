import LongRunVariance.ShiftBound
import LongRunVariance.Exceptional

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real MeasureTheory Finset
open scoped NNReal
variable {m : ℕ}

lemma continuous_frequency (ls : Fin m → Layer) (j : ℤ) :
    Continuous (frequency ls j) := by
  simp_rw [show frequency ls j = fun ξ => ∑' v,
    toEnd (fun i => bare (ls i)) j v * phase (argument v ξ) from funext (frequency_sum ls j)]
  refine continuous_tsum ?_ (endpoint_sum (fun i => bare (ls i)) j).norm ?_
  swap
  · intro v ξ
    simp [norm_mul,phase_norm]
  · intro v
    unfold phase argument
    fun_prop

theorem normal_lower {C : ℝ} (hc : 0 ≤ C) (ls : Fin m → Layer)
    (bound : ∀ i t, ‖series (ls i).kernel t‖ ≤ C) (j : ℤ)
    (q : Fin m → ℝ≥0) (diag : ∀ i k, (ls i).diagonal k = (exp (-(q i:ℝ)*((k:ℝ)/2)^2/2):ℂ))
    {V : ℝ} (v : ∑ i, (q i:ℝ) ≤ V) {b R B : ℝ} (hb : 0 ≤ b) (hB : 0 ≤ B)
    (small : ∀ ξ, (∀ i, |tilt ξ i| ≤ 1/R) → -B ≤ (frequency ls j ξ).re) :
    -B - C^m*(m*(2*exp (-b/R+V*b^2/2))) ≤
      (propagate (pointMass 0) (List.ofFn ls) j).re := by
  have hf : Integrable (frequency ls j) (normals q) :=
    (integrable_const (C^m)).mono' (continuous_frequency ls j).aestronglyMeasurable
      (ae_of_all _ (frequency_bound hc ls bound j))
  rw [← normal_average ls q diag j]
  refine le_trans ?_ (le_of_eq (integral_re hf))
  exact average_lower q v hb hB (pow_nonneg hc _) _ hf.re small
    (fun ξ => (abs_le.mp ((Complex.abs_re_le_norm _).trans (frequency_bound hc ls bound j ξ))).1)

#print axioms normal_lower
end
end LongRunVariance.Symbol.Propagation
