import LongRunVariance.FreeMean
namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real MeasureTheory Finset
open scoped NNReal
variable {m : ℕ}

theorem free_uniform {C : ℝ} (hc : 0 ≤ C)
    (ls : Fin m → Layer) (bound : ∀ i t, ‖series (ls i).kernel t‖ ≤ C)
    (q : Fin m → ℝ≥0)
    (diag : ∀ i j, (ls i).diagonal j = (exp (-(q i:ℝ)*((j:ℝ)/2)^2/2):ℂ)) :
    ‖∑' j, propagate (pointMass 0) (List.ofFn ls) j‖ ≤ C^m := by
  rw [← free_average ls q diag]
  have bd (ξ) : ‖freeSymbol ls ξ‖ ≤ C^m := by
    unfold freeSymbol
    apply (Finset.norm_prod_le _ _).trans
    exact (prod_le_prod₀ (s := univ) (fun _ _ => norm_nonneg _)
      (fun i _ => free_factor_bound _ (bound i) (tilt ξ i))).trans_eq (by simp)
  have g := norm_integral_le_of_norm_le (f := freeSymbol ls)
    (integrable_const (μ := normals q) (C^m)) (ae_of_all _ bd)
  simpa only [integral_const,probReal_univ,one_smul] using g

#print axioms free_uniform
end
end LongRunVariance.Symbol.Propagation
