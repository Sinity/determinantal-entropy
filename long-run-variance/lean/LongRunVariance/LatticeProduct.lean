import LongRunVariance.SymbolConditions

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset

def latticeProd {n : ℕ} (R : ℝ) (w : Fin n → ℂ) (t : ℝ) :=
  ∏ i, latticeFactor R (t+w i)

def shiftBox {n : ℕ} (R : ℝ) (w : Fin n → ℂ) :=
  ∀ i, |(w i).re| ≤ 1/R ∧ |(w i).im| ≤ 1/R

lemma shift_im {R : ℝ} {n : ℕ} {w : Fin n → ℂ} (h : shiftBox R w)
    (p : 0 < R) (t : ℝ) (i : Fin n) : |((t:ℂ)+w i).im| ≤ 2/R := by
  rw [Complex.add_im,Complex.ofReal_im,zero_add]
  exact ((h i).2).trans (div_le_div_of_nonneg_right (by norm_num) p.le)

lemma scale_exp {n : ℕ} {R : ℝ} (h : SymbolScale n R) :
    exp (1/(n:ℝ))^n = exp 1 := by rw [← exp_nat_mul,mul_div_cancel₀ _ h.pos.ne']

lemma lattice_product_norm {n : ℕ} {R : ℝ} (h : SymbolScale n R)
    {w : Fin n → ℂ} (b : shiftBox R w) (t : ℝ) : ‖latticeProd R w t‖ ≤ exp 1 := by
  unfold latticeProd
  apply (Finset.norm_prod_le _ _).trans
  apply (prod_le_prod₀ (s := univ) (fun _ _ => norm_nonneg _)
    (fun i _ => h.factor (shift_im b h.rpos t i))).trans_eq
  rw [prod_const,card_univ,Fintype.card_fin,scale_exp h]

lemma lattice_product_dist {n : ℕ} {R : ℝ} (h : SymbolScale n R)
    {w : Fin n → ℂ} (b : shiftBox R w) {t : ℝ} (ht : |t| ≤ 1) :
    ‖latticeProd R w t-1‖ ≤ exp 1/R^8 := by
  have g (i : Fin n) : |((t:ℂ)+w i).re| ≤ 2 := by
    rw [Complex.add_re,Complex.ofReal_re]
    apply (abs_add_le _ _).trans
    linarith [((b i).1).trans ((div_le_one h.rpos).mpr h.large)]
  have p := h.rpos
  have q := h.pos
  have a := product_near (one_le_exp_iff.mpr (by positivity : 0 ≤ 1/(n:ℝ)))
    (latticeCost_pos R).le (fun i => latticeFactor R (t+w i))
    (fun i => h.factor (shift_im b p t i))
    (fun i => lattice_dist h.large h.unit (shift_im b p t i) (g i))
  rw [scale_exp h] at a
  apply a.trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.cost q.le)
    (exp_pos 1).le).trans_eq
  field_simp

#print axioms lattice_product_dist
end
end LongRunVariance.Symbol.Propagation
