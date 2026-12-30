import LongRunVariance.SymbolStrip

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real

lemma norm_coords {R : ℝ} (p : 0 < R) {z : ℂ} (h : ‖(R:ℂ)*z‖ ≤ 2) :
    |z.im| ≤ 2/R ∧ |z.re| ≤ 2/R := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p,mul_comm,← le_div_iff₀ p] at h
  exact ⟨(Complex.abs_im_le_norm _).trans h,(Complex.abs_re_le_norm _).trans h⟩

lemma symbol_mul_near {a b : ℂ} {s t : ℝ} (ha : ‖a-1‖ ≤ s) (hu : ‖a‖ ≤ 2)
    (hb : ‖b-1‖ ≤ t) : ‖a*b-1‖ ≤ 2*t+s := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ a _).trans
  rw [← mul_sub_one,norm_mul]
  exact add_le_add (mul_le_mul hu hb (norm_nonneg _) (by norm_num)) ha

theorem symbol_local : ∃ J : ℝ, 0 ≤ J ∧ ∀ (n : ℕ) (R : ℝ), SymbolScale n R →
    J ≤ n → ∀ z : ℂ, ‖(R:ℂ)*z‖ ≤ 2 →
    ‖stepSymbol n R z - 1‖ ≤ J/((n:ℝ)*R^2) := by
  obtain ⟨K,k,g⟩ := center_local
  refine ⟨4*K+1,by linarith,?_⟩
  intro n R h hn z hz
  obtain ⟨i,r⟩ := norm_coords h.rpos hz
  have b : |z.re| ≤ 2 := r.trans (div_le_self (by norm_num) h.large)
  have c : ‖centered R z / n‖ ≤ K/((n:ℝ)*R^2) := by
    rw [norm_div,Complex.norm_natCast,mul_comm (n:ℝ),← div_div]
    exact div_le_div_of_nonneg_right (g R h.large z hz) h.pos.le
  have d : K/((n:ℝ)*R^2) ≤ 1 := (div_le_one (mul_pos h.pos (pow_pos h.rpos _))).mpr
    (le_trans (by linarith : K ≤ n) (le_mul_of_one_le_right h.pos.le (one_le_pow₀ h.large)))
  have a := (Complex.norm_exp_sub_one_le (c.trans d)).trans
    (mul_le_mul_of_nonneg_left c (by norm_num))
  have u := (lattice_norm h.large h.unit i).trans (show 1+latticeCost R ≤ 2 by linarith [h.unit])
  apply (symbol_mul_near ((lattice_dist h.large h.unit i b).trans h.tiny) u a).trans_eq
  ring

#print axioms symbol_local
end
end LongRunVariance.Symbol.Propagation
