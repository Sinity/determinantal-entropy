import LongRunVariance.GoodSplit

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset
variable {n : ℕ} {R N L T : ℝ} {A : ℤ → ℝ}

def smallScores {m : ℕ} (τ : ℝ) (f : Fin m → ℝ) := ∀ i, |partialSums f i| < τ

def GoodRecord (τ N L : ℝ) (s : Fin (n+1) → ℤ) (y : Label n) :=
  ∀ j : JumpSlot y.1.val,
    smallScores τ (scores N L (leftStart s y.2 j) (leftData s j)) ∧
    smallScores τ (scores N L (rightStart s y.2 j) (rightData s j))

lemma small_tilt {m : ℕ} (hr : 0 < R) (f : Fin m → ℝ) (h : smallScores (1/(100*R)) f) :
    ∀ i, |tilt f i| ≤ 1/(4*R) := by
  have p : 0 ≤ 1/(100*R) := by positivity
  intro i
  exact (tilt_bound f p (fun j => by linarith [h j]) i).trans (by field_simp <;> norm_num)

theorem split_good_record (hr : 0 < R) (ht : 1 ≤ T) (sa : ∀ i, A (-i-1) = A i)
    (η : ℝ) (s : Fin (n+1) → ℤ) (y : Label n) (h : GoodRecord (1/(100*R)) N L s y) :
    SplitRecord R η T N L A s y := by
  exact good_split ht y.1.property sa η y.2 (fun j =>
    ⟨small_tilt hr _ (h j).1,small_tilt hr _ (h j).2⟩)

#print axioms split_good_record
end
end LongRunVariance.Symbol.Propagation
