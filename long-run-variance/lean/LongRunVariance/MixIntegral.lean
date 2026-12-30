import LongRunVariance.Retained
import LongRunVariance.PairTest
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace LongRunVariance.Symbol
noncomputable section
open Real MeasureTheory

def mixedTerm (x : ℝ) (y : ℤ → ℤ → ℝ) (f g : ℤ → ℂ) (p : ℤ × ℤ) (u : ℝ) :=
  f p.1*g p.2*((shiftedBump x (y p.1 p.2) u / smooth x : ℝ):ℂ)

lemma mixed_integrable (x K : ℝ) (y : ℤ → ℤ → ℝ) (f g : ℤ → ℂ) (p : ℤ × ℤ) :
    IntegrableOn (mixedTerm x y f g p) (retainedSet K) :=
  (((shifted_int x (y p.1 p.2)).div_const (smooth x)).ofReal.const_mul (f p.1*g p.2)).integrableOn

lemma mixed_major (x K : ℝ) (y : ℤ → ℤ → ℝ) (f g : ℤ → ℂ) (p : ℤ × ℤ) :
    (∫ u in retainedSet K, ‖mixedTerm x y f g p u‖) =
    ‖testTerm f g (fun i j => retained x (y i j) K) p‖ := by
  have pos (u : ℝ) : 0 ≤ shiftedBump x (y p.1 p.2) u / smooth x :=
    div_nonneg (mul_nonneg (exp_pos _).le (exp_pos _).le) (smooth_pos _).le
  simp only [mixedTerm,testTerm,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (pos _),abs_of_nonneg (retained_nonneg _ _ _),integral_const_mul,
    integral_div]
  rfl

theorem retained_integral {R T A B : ℝ} (hr : 1 ≤ R) (ht : 16*R ≤ T)
    (ha : 0 ≤ A) (hb : 0 ≤ B) {f g : ℤ → ℂ} (hf : TestTail R A f) (hg : TestTail R B g)
    (x K : ℝ) (y : ℤ → ℤ → ℝ) (hy : ∀ i j, |y i j| ≤ (radius i+radius j)/T) :
    (∑' p, testTerm f g (fun i j => retained x (y i j) K) p) =
      ∫ u in retainedSet K, ∑' p, mixedTerm x y f g p u := by
  have e (i j) : |retained x (y i j) K| ≤ 1*exp (2*((radius i+radius j)/T)) := by
    rw [abs_of_nonneg (retained_nonneg _ _ _),one_mul]
    exact (retained_le _ _ _).trans (exp_le_exp.mpr (by linarith [hy i j,abs_nonneg (y i j)]))
  have s := (test_bound hr ht ha hb zero_le_one hf hg e).1.norm
  have sm : Summable (fun p => ∫ u in retainedSet K, ‖mixedTerm x y f g p u‖) := by
    simp_rw [mixed_major]
    exact s
  rw [← integral_tsum_of_summable_integral_norm (mixed_integrable x K y f g) sm]
  apply tsum_congr
  intro p
  rw [testTerm]
  unfold mixedTerm
  rw [integral_const_mul,integral_complex_ofReal,integral_div]
  rfl

#print axioms retained_integral
end
end LongRunVariance.Symbol
