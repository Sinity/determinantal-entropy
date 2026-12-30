import LongRunVariance.CutSelect
import LongRunVariance.CutWeight

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset
variable {n : ℕ}

lemma endpoint_iff (s v : Fin (n+1) → ℤ) :
    displacement (oddSteps v) = ending s ↔ height v (Fin.last n) = s (Fin.last n) := by
  change (∑ i, embedOdd (v i)) = _ ↔ _
  rw [sum_odd,ending]
  unfold doubled
  omega

lemma path_observed (v : Fin (n+1) → ℤ) (i : Fin (n+1)) :
    (pathAt 0 v (i.val+1):ℝ)/2 = Symbol.displacement v i := by
  rw [pathAt,zero_add,running_odd,odd_prefix,Symbol.displacement_eq]
  rfl

theorem empty_walk (η : ℝ) (A b : ℤ → ℝ) (N L : ℝ) (s : Fin (n+1) → ℤ) :
    emptyWeight η A b (rawEdge N L) s =
      (1-η)^(n+1)*∑' v : Fin (n+1) → ℤ,
        if displacement (oddSteps v) = ending s then walkWeight A N L (padData (observed s)) 0 v
        else 0 := by
  let S := {v : Fin (n+1) → ℤ | height v (Fin.last n) = s (Fin.last n)}
  have e : (∑' v : Fin (n+1) → ℤ,
        if displacement (oddSteps v) = ending s then walkWeight A N L (padData (observed s)) 0 v
        else 0) = ∑' v : S, walkWeight A N L (padData (observed s)) 0 v.val := by
    rw [tsum_subtype S (walkWeight (m := n+1) A N L (padData (observed s)) 0)]
    exact tsum_congr fun v => by simp [S,Set.indicator,endpoint_iff]
  rw [e,empty_identity,emptyKernel,← tsum_mul_left,← tsum_mul_left]
  apply tsum_congr
  intro v
  rw [walkWeight,prod_mul_distrib,Fin.prod_univ_castSucc (fun i : Fin (n+1) =>
    exp (siteLog N L ((pathAt 0 v.val (i.val+1):ℝ)/2) (padData (observed s) i.val)))]
  have a (i : Fin n) : padData (observed s) i.castSucc.val = some (observed s i) := by
    simp [padData]
  simp only [path_observed,a,Fin.val_last,show padData (observed s) n = none by simp [padData],
    siteLog,exp_zero,mul_one,startWeight,edgeFactor,zero_add,← Real.exp_sum,sum_sub_distrib]
  rw [Real.exp_sub]
  field_simp

#print axioms empty_walk
end
end LongRunVariance.Symbol.Propagation
