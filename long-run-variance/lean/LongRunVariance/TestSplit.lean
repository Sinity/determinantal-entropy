import LongRunVariance.MixIntegral
import LongRunVariance.BroadReplace

namespace LongRunVariance.Symbol
noncomputable section
open Real MeasureTheory

theorem test_split {R T A B : ℝ} (hr : 1 ≤ R) (ht : 16*R ≤ T)
    (ha : 0 ≤ A) (hb : 0 ≤ B) {f g : ℤ → ℂ} (hf : TestTail R A f) (hg : TestTail R B g)
    (x K : ℝ) (y : ℤ → ℤ → ℝ) (hy : ∀ i j, |y i j| ≤ (radius i+radius j)/T) :
    ‖broadTest f g x y - (∫ u in retainedSet K, ∑' p, mixedTerm x y f g p u)‖ ≤
      A*B*(discardC*exp (-K))*(34*R)^2 := by
  let w (i j) := retained x (y i j) K
  have e (i j) : |w i j| ≤ 1*exp (2*((radius i+radius j)/T)) := by
    rw [abs_of_nonneg (retained_nonneg _ _ _),one_mul]
    exact (retained_le _ _ _).trans (exp_le_exp.mpr (by linarith [hy i j,abs_nonneg (y i j)]))
  have s := (test_bound hr ht ha hb zero_le_one hf hg (ratio_bound x hy)).1
  have t := (test_bound hr ht ha hb zero_le_one hf hg e).1
  rw [← retained_integral hr ht ha hb hf hg x K y hy,broadTest]
  change ‖_ - ∑' p, testTerm f g w p‖ ≤ _
  rw [← s.tsum_sub t]
  apply le_trans _ (discarded_test hr ht ha hb hf hg x K y hy)
  apply le_of_eq
  congr 1
  apply tsum_congr
  intro p
  simp only [testTerm,w,ratio,← split_ratio x (y p.1 p.2) K,Complex.ofReal_add]
  ring

#print axioms test_split
end
end LongRunVariance.Symbol
