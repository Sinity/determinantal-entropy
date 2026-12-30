import LongRunVariance.FreeEstimate

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real MeasureTheory Finset
open scoped NNReal
variable {m : ℕ}

theorem free_close {C ε R b V : ℝ} (hc : 1 ≤ C) (he : 0 ≤ ε) (hb : 0 ≤ b)
    (ls : Fin m → Layer) (bound : ∀ i t, ‖series (ls i).kernel t‖ ≤ C)
    (close : ∀ i, closeStep R ε (ls i))
    (q : Fin m → ℝ≥0) (v : ∑ i, (q i:ℝ) ≤ V)
    (diag : ∀ i j, (ls i).diagonal j = (exp (-(q i:ℝ)*((j:ℝ)/2)^2/2):ℂ)) :
    ‖(∑' j, propagate (pointMass 0) (List.ofFn ls) j) - 1‖ ≤
      m*ε*C^m + (C^m+1)*(m*(2*exp (-b/R+V*b^2/2))) := by
  have cp : 0 ≤ C := by linarith
  have bd (ξ) : ‖freeSymbol ls ξ‖ ≤ C^m := by
    unfold freeSymbol
    apply (Finset.norm_prod_le _ _).trans
    exact (prod_le_prod₀ (s := univ) (fun _ _ => norm_nonneg _)
      (fun i _ => free_factor_bound _ (bound i) (tilt ξ i))).trans_eq (by simp)
  have f : Integrable (freeSymbol ls) (normals q) :=
    (integrable_const (C^m)).mono' (free_continuous ls).aestronglyMeasurable (ae_of_all _ bd)
  have g (ξ) : ‖freeSymbol ls ξ - 1‖ ≤ m*ε*C^m + (C^m+1)*penalty b R ξ := by
    by_cases h : ∀ i, |tilt ξ i| ≤ 1/R
    · exact (product_near hc he _ (fun i => free_factor_bound _ (bound i) (tilt ξ i))
        (fun i => close i _ (h i))).trans
        (le_add_of_nonneg_right (mul_nonneg (by positivity) (penalty_nonneg _ _ _)))
    push Not at h
    obtain ⟨i,hi⟩ := h
    have le := le_mul_of_one_le_right (by positivity : 0 ≤ C^m+1) (penalty_large hb R ξ i hi.le)
    have u := norm_sub_le (freeSymbol ls ξ) 1
    rw [norm_one] at u
    linarith [bd ξ,show 0 ≤ (m:ℝ)*ε*C^m by positivity]
  have t := (penalty_integrable q b R).const_mul (C^m+1)
  have a : Integrable (fun ξ => m*ε*C^m + (C^m+1)*penalty b R ξ) (normals q) :=
    (integrable_const _).add t
  have u := norm_integral_le_of_norm_le (f := fun ξ => freeSymbol ls ξ - 1) a (ae_of_all _ g)
  rw [integral_sub f (integrable_const _),integral_const,probReal_univ,one_smul,
    integral_add (integrable_const _) t,integral_const,probReal_univ,one_smul,integral_const_mul,
    free_average ls q diag] at u
  exact u.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (penalty_mean q v b R) (by positivity)))

#print axioms free_close
end
end LongRunVariance.Symbol.Propagation
