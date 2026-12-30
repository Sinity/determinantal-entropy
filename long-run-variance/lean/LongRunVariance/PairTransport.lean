import LongRunVariance.InteriorTest

namespace LongRunVariance.Symbol.Propagation
noncomputable section

variable {α β γ δ : Type}

theorem pair_transport (w : α → ℝ) (v : β → ℝ) (x : γ → ℝ) (y : δ → ℝ)
    (a : α → ℤ) (b : β → ℤ) (c : γ → ℤ) (d : δ → ℤ) (l r : ℝ)
    (left : ∀ f : ℤ → ℝ, (∑' i, w i * f (a i)) = l * ∑' i, x i * f (c i))
    (right : ∀ f : ℤ → ℝ, (∑' j, v j * f (b j)) = r * ∑' j, y j * f (d j))
    (k : ℤ → ℤ → ℝ)
    (s : Summable (fun p : α × β => w p.1*v p.2*k (a p.1) (b p.2)))
    (t : Summable (fun p : γ × δ => x p.1*y p.2*k (c p.1) (d p.2))) :
    (∑' p : α × β, w p.1*v p.2*k (a p.1) (b p.2)) =
      l*r * ∑' p : γ × δ, x p.1*y p.2*k (c p.1) (d p.2) := by
  rw [s.tsum_prod,t.tsum_prod]
  simp only [mul_assoc,tsum_mul_left]
  rw [left (fun i => ∑' j, v j*k i (b j))]
  have e (i : γ) : x i * (∑' j, v j*k (c i) (b j)) = r * (x i * ∑' j, y j*k (c i) (d j)) := by
    rw [right (k (c i)),mul_left_comm]
  simp_rw [e,tsum_mul_left]

lemma pair_finite {w : α → ℝ} {v : β → ℝ} (hw : Summable w) (hv : Summable v)
    (a : α → ℤ) (b : β → ℤ) {T : ℝ} (ht : 1 ≤ T) (r : ℤ) :
    Summable (fun p : α × β => w p.1*v p.2*jumpRatio T r (a p.1) (b p.2)) := by
  apply Summable.of_norm_bounded ((summable_mul_of_summable_norm hw.norm hv.norm).norm.mul_right
    (upper / smooth ((r:ℝ)/2/T)))
  intro p
  rw [norm_mul,Real.norm_eq_abs (jumpRatio _ _ _ _),jump_ratio ht]
  exact mul_le_mul_of_nonneg_left (uniform_ratio _ _ _ _) (norm_nonneg _)

#print axioms pair_transport
#print axioms pair_finite
end
end LongRunVariance.Symbol.Propagation
