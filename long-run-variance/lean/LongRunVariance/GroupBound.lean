import LongRunVariance.PieceProduct
import LongRunVariance.TestFamily

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset

lemma test_upper {k : ℕ} (f : Fin k → ℝ) (h : ∑ i, |f i-1| ≤ 1/2) :
    |∏ i, f i| ≤ exp (1/2) := by
  rw [Finset.abs_prod]
  apply le_trans _ (exp_le_exp.mpr h)
  rw [Real.exp_sum]
  apply prod_le_prod₀ (fun _ _ => abs_nonneg _)
  intro i _
  have g := abs_sub_abs_le_abs_sub (f i) 1
  rw [abs_one] at g
  linarith [add_one_le_exp |f i-1|]

variable {k m t : ℕ} {R N L T D : ℝ} {A : ℤ → ℝ}

theorem group_bound (hr : 0 < R) (hn : 0 ≤ N) (hd : 0 ≤ D) (ht : 0 < (t:ℝ))
    (strip : Strip (onOdd A) R (exp (D/t))) (fam : FamilyBound t T L hr hn strip)
    (len : Fin k → ℕ) (xs : ∀ i, Segment R N L (len i)) (d : Fin k → ℤ)
    (hl : (∑ i, len i) ≤ t) (ys : Fin m → Test R T) (hy : (∑ i, (ys i).size) ≤ t) :
    |(∏ i, pieceKernel (xs i) A (d i)) * ∏ j, ((ys j).value hr hn strip L).re| ≤
      exp (D+1/2-(∑ i, |(d i:ℝ)|/2)/(2*R)) := by
  have b := (piece_product hr hn (exp_pos _).le strip len xs d).2.trans (piece_scale ht hd hl _ _)
  have e := test_upper _ (fam m ys hy)
  rw [abs_mul]
  exact (mul_le_mul b e (abs_nonneg _) (exp_pos _).le).trans_eq (by rw [← exp_add]; congr 1; ring)

#print axioms group_bound
end
end LongRunVariance.Symbol.Propagation
