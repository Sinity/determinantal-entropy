import LongRunVariance.Phase
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open MeasureTheory Finset
variable {m : ℕ}

theorem averaged_coefficient (ls : Fin m → Layer) (j : ℤ)
    (μ : Measure (Fin m → ℝ)) [IsProbabilityMeasure μ]
    (h : ∀ v : Fin m → ℤ, (∫ ξ, phase (argument v ξ) ∂μ) =
      ∏ i, (ls i).diagonal (partialSums v i)) :
    (∫ ξ, frequency ls j ξ ∂μ) = propagate (pointMass 0) (List.ofFn ls) j := by
  let w := toEnd (fun i => bare (ls i)) j
  let f (v : Fin m → ℤ) (ξ : Fin m → ℝ) := w v * phase (argument v ξ)
  have he (v ξ) : ‖f v ξ‖ = ‖w v‖ := by simp [f,norm_mul,phase_norm]
  have hi (v) : Integrable (f v) μ := by
    refine (integrable_const (‖w v‖)).mono' ?_ (ae_of_all _ fun ξ => (he v ξ).le)
    apply Continuous.aestronglyMeasurable
    unfold f phase argument
    fun_prop
  have hs : Summable (fun v => ∫ ξ, ‖f v ξ‖ ∂μ) := by
    simp_rw [he,integral_const,probReal_univ,one_smul]
    exact (endpoint_sum _ _).norm
  simp_rw [frequency_sum]
  rw [← integral_tsum_of_summable_integral_norm hi hs,propagate_eq]
  apply tsum_congr
  intro v
  unfold f w
  rw [integral_const_mul,h]
  unfold toEnd
  split
  · simp only [walk,bare,mul_one,prod_mul_distrib]
  · simp

#print axioms averaged_coefficient
end
end LongRunVariance.Symbol.Propagation
