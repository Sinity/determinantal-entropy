import LongRunVariance.EdgeMoment

noncomputable section
namespace LongRunVariance.Symbol
open Real

theorem edge_normalizer {L N : ℝ} (hl : 0 < L) (hn : 1 ≤ N) :
    ∃ c : ℝ, 0 < c ∧ HasSum (fun i : ℤ => c / cosh ((i:ℝ)/L) ^ N) 1 := by
  let f (i : ℤ) := (cosh ((i:ℝ)/L) ^ N)⁻¹
  have pos (i : ℤ) : 0 < f i := inv_pos.mpr (Real.rpow_pos_of_pos (cosh_pos _) _)
  have g : Summable (fun n : ℕ => f n) := by
    have q := summable_geometric_of_lt_one (exp_pos (-(1/L))).le
      (Real.exp_lt_one_iff.mpr (by simp [hl]))
    apply Summable.of_nonneg_of_le (fun n : ℕ => (pos ↑n).le) _ (q.mul_left 2)
    intro n
    simp only [f,Int.cast_natCast,← Real.exp_nat_mul]
    rw [show (n:ℝ)* -(1/L) = -((n:ℝ)/L) by ring,Real.exp_neg]
    have h := Real.rpow_le_rpow_of_exponent_le (one_le_cosh ((n:ℝ)/L)) hn
    rw [Real.rpow_one] at h
    apply (inv_anti₀ (cosh_pos _) h).trans
    rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (cosh_pos _) (exp_pos _),Real.cosh_eq]
    linarith [exp_pos (-((n:ℝ)/L))]
  have t : Summable f := by
    apply summable_int_iff_summable_nat_and_neg.mpr
    exact ⟨g,by simpa only [f,Int.cast_neg,neg_div,cosh_neg] using g⟩
  have ht := t.tsum_pos (fun i => (pos i).le) 0 (pos 0)
  refine ⟨_,inv_pos.mpr ht,?_⟩
  have g := t.hasSum.mul_left (∑' i, f i)⁻¹
  rw [inv_mul_cancel₀ ht.ne'] at g
  simpa only [f,div_eq_mul_inv] using g

#print axioms edge_normalizer
end LongRunVariance.Symbol
