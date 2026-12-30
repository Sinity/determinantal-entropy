import LongRunVariance.RetainedMean

namespace LongRunVariance.Symbol
noncomputable section
open Real MeasureTheory

lemma continuous_mixed {f g : ℤ → ℂ} (hf : Summable f) (hg : Summable g)
    (x : ℝ) (y : ℤ → ℤ → ℝ) : Continuous fun t => ∑' p, mixedTerm x y f g p t := by
  have sm := (summable_mul_of_summable_norm hf.norm hg.norm).norm.div_const (smooth x)
  refine continuous_tsum ?_ sm ?_
  · intro p
    unfold mixedTerm shiftedBump bump
    fun_prop
  · intro p t
    have e : shiftedBump x (y p.1 p.2) t ≤ 1 := by
      rw [shift_bump,bump,exp_le_one_iff]
      exact sub_nonpos.mpr (le_trans (neg_nonpos.mpr (abs_nonneg _)) (by positivity))
    have z : 0 ≤ shiftedBump x (y p.1 p.2) t :=
      mul_nonneg (exp_pos _).le (exp_pos _).le
    rw [mixedTerm,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
      (div_nonneg z (smooth_pos _).le),← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) e) (smooth_pos _).le

theorem broad_mean {R T A B ε : ℝ} (hr : 1 ≤ R) (ht : 16*R ≤ T)
    (ha : 0 ≤ A) (hb : 0 ≤ B) {f g : ℤ → ℂ} (hf : TestTail R A f) (hg : TestTail R B g)
    (sf : Summable f) (sg : Summable g)
    (x K : ℝ) (y : ℤ → ℤ → ℝ) (hy : ∀ i j, |y i j| ≤ (radius i+radius j)/T)
    (he : 0 ≤ ε) (h : ∀ t ∈ retainedSet K,
    ‖(∑' p, mixedTerm x y f g p t) - (weightAt x t:ℂ)‖ ≤ ε*weightAt x t) :
    ‖broadTest f g x y - 1‖ ≤ ε + (1+A*B*(34*R)^2)*discardC*exp (-K) := by
  have a := test_split hr ht ha hb hf hg x K y hy
  have b := mean_close x K he (continuous_mixed sf sg x y) h
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add a b).trans_eq (by ring))

#print axioms broad_mean
end
end LongRunVariance.Symbol
