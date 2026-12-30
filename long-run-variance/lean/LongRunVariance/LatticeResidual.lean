import LongRunVariance.LatticeProduct

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real

lemma lattice_residual {n : ℕ} {R : ℝ} (h : SymbolScale n R)
    {w : Fin n → ℂ} (b : shiftBox R w) {t : ℝ} (ht : |t| ≤ π) :
    ‖latticeProd R w t-1‖ * ‖(thick (1/R^8) t : ℂ)‖ ≤ (2*exp 1+1)/R^8 := by
  have p := h.rpos
  have q : 0 < 1/R^8 := by positivity
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (thick_pos q t),thick]
  rcases le_or_gt |t| 1 with a|a
  · have g : baseValue t+1/R^8 ≤ 2 := by
      linarith [(base_range t).2,(div_le_one (by positivity : 0 < R^8)).mpr (one_le_pow₀ h.large)]
    apply (mul_le_mul (lattice_product_dist h b a) g (thick_pos q t).le (by positivity)).trans
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · rw [baseValue,angleJet_start,target_outside ht a,Complex.zero_re,zero_add,← mul_div_assoc,mul_one]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have g := norm_sub_le (latticeProd R w t) 1
    rw [norm_one] at g
    linarith [lattice_product_norm h b t,exp_pos 1]

lemma box_scaled {n : ℕ} {R : ℝ} (h : SymbolScale n R)
    {w : Fin n → ℂ} (b : shiftBox R w) (i : Fin n) : ‖(R:ℂ)*w i‖ ≤ 2 := by
  have p := h.rpos
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p]
  have g := norm_add_le (((w i).re:ℝ):ℂ) ((w i).im * Complex.I)
  rw [Complex.re_add_im,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs] at g
  apply (mul_le_mul_of_nonneg_left (g.trans (add_le_add (b i).1 (b i).2)) p.le).trans
  rw [mul_add,mul_div_cancel₀ _ p.ne']
  norm_num

#print axioms lattice_residual
end
end LongRunVariance.Symbol.Propagation
