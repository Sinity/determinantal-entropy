import LongRunVariance.PairWalk
import LongRunVariance.JumpRatio

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real
variable {m n : ℕ}

def walkPair (ls : Fin m → Layer) (rs : Fin n → Layer) (x : ℝ) (y : ℤ → ℤ → ℝ)
    (p : (Fin m → ℤ) × (Fin n → ℤ)) :=
  walk ls p.1*walk rs p.2*(ratio x y (displacement p.1) (displacement p.2):ℂ)

theorem walk_expansion (ls : Fin m → Layer) (rs : Fin n → Layer) (x : ℝ)
    (y : ℤ → ℤ → ℝ) :
    HasSum (walkPair ls rs x y) (broadTest (endpoint ls) (endpoint rs) x y) := by
  have s : Summable (walkPair ls rs x y) :=
    ratio_sum (walk_sum ls) (walk_sum rs) displacement displacement x y
  have t : Summable (testTerm (endpoint ls) (endpoint rs) (ratio x y)) :=
    ratio_sum (free_entry ls).summable (free_entry rs).summable id id x y
  let h (i : ℤ) := ∑' j, endpoint rs j*(ratio x y i j:ℂ)
  have sm : Summable (fun v => walk ls v*h (displacement v)) := by
    apply Summable.of_norm_bounded ((walk_sum ls).norm.mul_right
      (∑' j, ‖endpoint rs j‖*(upper/smooth x)))
    intro v
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (ratio_row rs x y _) (norm_nonneg _)
  have e := (weighted_endpoint ls h sm).tsum_eq
  apply s.hasSum_iff.mpr
  rw [broadTest,s.tsum_prod,t.tsum_prod]
  calc
    _ = ∑' v, walk ls v*h (displacement v) := by
      apply tsum_congr
      intro v
      unfold h
      rw [← weighted_right,← tsum_mul_left]
      exact tsum_congr fun w => by simp only [walkPair,mul_assoc]
    _ = ∑' i, endpoint ls i*h i := e.symm
    _ = _ := by
      apply tsum_congr
      intro i
      unfold h
      rw [← tsum_mul_left]
      exact tsum_congr fun j => by simp only [testTerm,mul_assoc]

#print axioms walk_expansion
end
end LongRunVariance.Symbol.Propagation
