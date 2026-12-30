import LongRunVariance.PieceKernel
import LongRunVariance.DependentProduct

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset
variable {R N L C : ℝ} {A : ℤ → ℝ} {k : ℕ}

theorem piece_product (hr : 0 < R) (hn : 0 ≤ N) (hc : 0 ≤ C) (strip : Strip (onOdd A) R C)
    (len : Fin k → ℕ) (xs : ∀ i, Segment R N L (len i)) (d : Fin k → ℤ) :
    HasSum (fun v : ∀ i, Fin (len i) → ℤ => ∏ i, pieceMass (xs i) A (d i) (v i))
      (∏ i, pieceKernel (xs i) A (d i)) ∧
    |∏ i, pieceKernel (xs i) A (d i)| ≤
      C^(∑ i, len i) * exp (-(∑ i, |(d i:ℝ)|/2)/(2*R)) := by
  have g (i) := piece_decay hr hn hc strip (xs i) (d i)
  refine ⟨dependent_product _ _ _ (fun i => (g i).1.hasSum),?_⟩
  rw [Finset.abs_prod]
  apply (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => (g i).2)).trans_eq
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,← Real.exp_sum]
  simp only [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),← sum_div,sum_neg_distrib]

lemma piece_scale {D : ℝ} {t m : ℕ} (ht : 0 < (t:ℝ)) (hd : 0 ≤ D) (hm : m ≤ t)
    (U R : ℝ) : exp (D/t)^m * exp (-U/(2*R)) ≤ exp (D-U/(2*R)) := by
  rw [← exp_natCast_mul,← exp_add,exp_le_exp,neg_div,sub_eq_add_neg]
  exact add_le_add ((mul_le_mul_of_nonneg_right (show (m:ℝ) ≤ t by exact_mod_cast hm)
    (div_nonneg hd ht.le)).trans_eq (by field_simp)) le_rfl

#print axioms piece_product
end
end LongRunVariance.Symbol.Propagation
