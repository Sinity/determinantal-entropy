import LongRunVariance.ProductIdentity
import LongRunVariance.LatticeResidual

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real

lemma base_complex (t : ℝ) : (baseValue t:ℂ) = targetWave (1/24) (angle t) := by
  rw [baseValue,angleJet_start,Complex.conj_eq_iff_re.mp (target_real (by norm_num) _)]

lemma residual_identity {n : ℕ} {R : ℝ} (h : SymbolScale n R)
    (w : Fin n → ℂ) (t : ℝ) :
    shiftedProduct R w t - (targetWave (1/24) (angle t) + smoothError R (rescale R w) t) =
      (latticeProd R w t-1)*thickWave R t*Complex.exp (averageError R (rescale R w) t) +
      ((1/R^8:ℝ):ℂ) := by
  rw [product_identity h,← base_complex,smoothError,Pi.mul_apply,thickWave,thick,Complex.ofReal_add]
  ring

lemma average_norm : ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) (R : ℝ), SymbolScale n R →
    ∀ w : Fin n → ℂ, shiftBox R w → ∀ t : ℝ,
      ‖Complex.exp (averageError R (rescale R w) t)‖ ≤ exp K := by
  obtain ⟨K,k,g⟩ := average_jet
  refine ⟨K,k,?_⟩
  intro n R h w b t
  rw [Complex.norm_exp,exp_le_exp]
  exact (Complex.re_le_norm _).trans (((g n h.pos R h.large (rescale R w)
    (box_scaled h b) t).value).trans (div_le_self k (gauge_floor h.large t)))

theorem residual_bound : ∃ D : ℝ, 0 ≤ D ∧ ∀ (n : ℕ) (R : ℝ), SymbolScale n R →
    ∀ w : Fin n → ℂ, shiftBox R w → ∀ t : ℝ, |t| ≤ π →
    ‖shiftedProduct R w t - (targetWave (1/24) (angle t) + smoothError R (rescale R w) t)‖ ≤ D/R^8 := by
  obtain ⟨K,k,g⟩ := average_norm
  refine ⟨(2*exp 1+1)*exp K+1,by positivity,?_⟩
  intro n R h w b t ht
  have p := h.rpos
  rw [residual_identity h,add_div,← div_mul_eq_mul_div]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 1/R^8)]
  exact add_le_add (mul_le_mul (lattice_residual h b ht) (g n R h w b t)
    (norm_nonneg _) (by positivity)) le_rfl

#print axioms residual_bound
end
end LongRunVariance.Symbol.Propagation
