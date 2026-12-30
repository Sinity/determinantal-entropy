import LongRunVariance.WalkTest

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real

lemma ratio_sum {α β : Type} {f : α → ℂ} {g : β → ℂ}
    (hf : Summable f) (hg : Summable g) (a : α → ℤ) (b : β → ℤ)
    (x : ℝ) (y : ℤ → ℤ → ℝ) :
    Summable (fun p : α × β => f p.1*g p.2*(ratio x y (a p.1) (b p.2):ℂ)) := by
  have sm := (summable_mul_of_summable_norm hf.norm hg.norm).norm.mul_right (upper/smooth x)
  apply Summable.of_norm_bounded sm
  intro p
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (uniform_ratio x y _ _) (norm_nonneg _)

lemma weighted_right {m : ℕ} (ls : Fin m → Layer) (x : ℝ) (y : ℤ → ℤ → ℝ) (i : ℤ) :
    (∑' v, walk ls v*(ratio x y i (displacement v):ℂ)) =
    ∑' j, endpoint ls j*(ratio x y i j:ℂ) := by
  symm
  apply (weighted_endpoint ls (fun j => (ratio x y i j:ℂ)) _).tsum_eq
  apply Summable.of_norm_bounded ((walk_sum ls).norm.mul_right (upper/smooth x))
  intro v
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (uniform_ratio x y _ _) (norm_nonneg _)

lemma ratio_row {n : ℕ} (rs : Fin n → Layer) (x : ℝ) (y : ℤ → ℤ → ℝ) (i : ℤ) :
    ‖∑' j, endpoint rs j*(ratio x y i j:ℂ)‖ ≤
      ∑' j, ‖endpoint rs j‖*(upper/smooth x) := by
  apply tsum_of_norm_bounded ((free_entry rs).summable.norm.mul_right (upper/smooth x)).hasSum
  intro j
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (uniform_ratio x y _ _) (norm_nonneg _)

#print axioms weighted_right
end
end LongRunVariance.Symbol.Propagation
