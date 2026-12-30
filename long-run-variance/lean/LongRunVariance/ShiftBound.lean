import LongRunVariance.Phase

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real MeasureTheory Finset
variable {m : ℕ}

lemma eval_series {a : ℤ → ℂ} (ha : Summable a) (x : AddCircle (1:ℝ)) :
    series a x = ∑' i, a i * AddCircle.fourier i x := by
  exact ((ContinuousMap.evalCLM ℂ x).hasSum (series_sum ha)).tsum_eq.symm

lemma shift_series (l : Layer) (u : ℝ) (x : AddCircle (1:ℝ)) :
    series (shift l u).kernel x = series l.kernel (↑(u/(4*π)) + x) := by
  rw [eval_series (shift l u).finite,eval_series l.finite]
  apply tsum_congr
  intro i
  have e : phase (u*((i:ℝ)/2)) = AddCircle.fourier i (↑(u/(4*π)) : AddCircle (1:ℝ)) := by
    rw [phase,AddCircle.fourier_coe_apply]
    have p : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    congr 1
    field_simp
    <;> ring
  change l.kernel i * phase _ * _ = _
  rw [e,AddCircle.fourier_apply,AddCircle.fourier_apply,AddCircle.fourier_apply,
    smul_add,AddCircle.toCircle_add,Circle.coe_mul,mul_assoc]

lemma coeff_norm (f : Wave) (j : ℤ) : ‖coeff j f‖ ≤ ‖f‖ := by
  change ‖AddCircle.fourierCoeff f j‖ ≤ _
  rw [AddCircle.fourierCoeff]
  have h : ∀ᵐ x ∂AddCircle.haarAddCircle, ‖AddCircle.fourier (-j) x • f x‖ ≤ ‖f‖ := by
    apply ae_of_all
    intro x
    rw [norm_smul,AddCircle.fourier_apply,Circle.norm_coe,one_mul]
    exact f.norm_coe_le_norm x
  simpa using norm_integral_le_of_norm_le_const h

theorem frequency_bound {C : ℝ} (hc : 0 ≤ C) (ls : Fin m → Layer)
    (bound : ∀ i t, ‖series (ls i).kernel t‖ ≤ C) (j : ℤ) (ξ : Fin m → ℝ) :
    ‖frequency ls j ξ‖ ≤ C^m := by
  apply (coeff_norm _ j).trans
  apply (Finset.norm_prod_le _ _).trans
  have g (i : Fin m) : ‖series (shift (ls i) (tilt ξ i)).kernel‖ ≤ C := by
    apply (ContinuousMap.norm_le _ hc).mpr
    intro x
    rw [shift_series]
    exact bound i _
  exact (prod_le_prod₀ (s := univ) (fun _ _ => norm_nonneg _) (fun i _ => g i)).trans_eq
    (by simp)

#print axioms frequency_bound
end
end LongRunVariance.Symbol.Propagation
