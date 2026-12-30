import LongRunVariance.Expansion

namespace LongRunVariance.Symbol.Propagation
noncomputable section

lemma entry_sum {C : ℝ} (hc : 0 ≤ C) (ls : List Layer)
    (h : ∀ l ∈ ls, ∀ t, ‖series l.kernel t‖ ≤ C)
    {v : ℤ → ℂ} (hv : Summable v) (j : ℤ) :
    Summable (fun i => v i * propagate (pointMass i) ls j) := by
  apply Summable.of_norm_bounded (hv.norm.mul_right (C^ls.length))
  intro i
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (entry_bound hc ls h i j) (norm_nonneg _)

lemma prop_append (xs ys : List Layer) (v : ℤ → ℂ) :
    propagate v (xs ++ ys) = propagate (propagate v xs) ys := by
  induction xs generalizing v with
  | nil => rfl
  | cons l xs ih => exact ih _

def bare (l : Layer) : Layer := ⟨l.kernel,fun _ => 1,l.finite,fun _ => by simp⟩

lemma bare_step (l : Layer) (v : ℤ → ℂ) (i : ℤ) :
    (bare l).step v i = convolve l.kernel v i := by simp [Layer.step,bare]

theorem difference {C : ℝ} (hc : 0 ≤ C) (xs ys : List Layer)
    (hx : ∀ l ∈ xs, ∀ t, ‖series l.kernel t‖ ≤ C)
    (hy : ∀ l ∈ ys, ∀ t, ‖series l.kernel t‖ ≤ C)
    (l r : Layer) (eq : l.kernel = r.kernel) (j : ℤ) :
    propagate (pointMass 0) (xs ++ l::ys) j - propagate (pointMass 0) (xs ++ r::ys) j =
      ∑' i, propagate (pointMass 0) (xs ++ [bare l]) i * (l.diagonal i - r.diagonal i) *
        propagate (pointMass i) ys j := by
  have v := (propagated xs hx (show Summable (pointMass 0) from (hasSum_ite_eq _ _).summable)).1
  rw [prop_append,prop_append,propagate,propagate,entry_expansion hc ys hy (l.step_sum v),
    entry_expansion hc ys hy (r.step_sum v),← (entry_sum hc ys hy (l.step_sum v) j).tsum_sub
      (entry_sum hc ys hy (r.step_sum v) j)]
  apply tsum_congr
  intro i
  rw [prop_append,propagate,propagate,bare_step,Layer.step,Layer.step,eq]
  ring

#print axioms difference
end
end LongRunVariance.Symbol.Propagation
