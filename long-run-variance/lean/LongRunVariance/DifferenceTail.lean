import LongRunVariance.TargetDeriv

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Filter Finset

def reserve (h : ℝ) (i : ℕ) := h/(1+i*h)

lemma tail_step {h : ℝ} (hp : 0 ≤ h) (hu : h ≤ 1) (i : ℕ) :
    (h/(1+i*h))^2 ≤ 2*(reserve h i-reserve h (i+1)) := by
  have p : 0 < 1+(i:ℝ)*h := by positivity
  have q : 0 < 1+((i:ℝ)+1)*h := by positivity
  unfold reserve
  rw [Nat.cast_add,Nat.cast_one]
  field_simp
  nlinarith [mul_nonneg (sq_nonneg h) (show 0 ≤ 1-h+i*h by
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hp])]

theorem difference_tail {h C : ℝ} (hp : 0 ≤ h) (hu : h ≤ 1) (hc : 0 ≤ C)
    {f : ℤ → ℂ} {a : ℂ} (s : HasSum f a)
    (b : ∀ j, ‖f j‖ ≤ C*(h/(1+|(j:ℝ)| * h))^2) : ‖a‖ ≤ 4*C*h := by
  apply le_of_tendsto s.nat_add_neg_add_one.tendsto_sum_nat.norm
  apply Eventually.of_forall
  intro n
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i ∈ range n, 4*C*(reserve h i-reserve h (i+1)) := by
      apply sum_le_sum
      intro i _
      have u := b (i:ℤ)
      have v := b (-((i:ℤ)+1))
      simp only [Int.cast_natCast,Int.cast_neg,Int.cast_add,Int.cast_one,abs_neg,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) i),abs_of_nonneg
          (by positivity : 0 ≤ (i:ℝ)+1)] at u v
      have g : h/(1+((i:ℝ)+1)*h) ≤ h/(1+i*h) := by
        apply div_le_div_of_nonneg_left hp (by positivity)
        gcongr; linarith
      have t := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) g 2) hc
      apply (norm_add_le _ _).trans
      linarith [mul_le_mul_of_nonneg_left (tail_step hp hu i) hc]
    _ ≤ _ := by
      rw [← mul_sum,sum_range_sub']
      have g : 0 ≤ reserve h n := by unfold reserve; positivity
      have e : reserve h 0 = h := by simp [reserve]
      rw [e]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ g) (by positivity)

#print axioms difference_tail
end
end LongRunVariance.Symbol.Propagation
