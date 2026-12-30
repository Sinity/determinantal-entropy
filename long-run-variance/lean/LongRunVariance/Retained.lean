import LongRunVariance.Discard

namespace LongRunVariance.Symbol
noncomputable section
open Real MeasureTheory Set

def retainedSet (K : ℝ) := {u : ℝ | |u| < K}
lemma retained_meas (K : ℝ) : MeasurableSet (retainedSet K) :=
  measurableSet_lt continuous_abs.measurable measurable_const

def retained (x y K : ℝ) :=
  (∫ t in retainedSet K, shiftedBump x y t) / smooth x

theorem split_ratio (x y K : ℝ) :
    retained x y K + discarded x y K = smooth (x+y)/smooth x := by
  have e : {t : ℝ | K ≤ |t|} = (retainedSet K)ᶜ := by ext; simp [retainedSet]
  rw [retained,discarded,e,← add_div,integral_add_compl (retained_meas _) (shifted_int _ _)]
  simpa only [integral_div] using mixture_ratio x y

theorem retained_mass (x K : ℝ) :
    |retained x 0 K - 1| ≤ discardC * exp (-K) := by
  have e := split_ratio x 0 K
  rw [add_zero,div_self (smooth_pos _).ne'] at e
  rw [show retained x 0 K - 1 = -discarded x 0 K by linarith,abs_neg,
    abs_of_nonneg (discarded_nonneg _ _ _)]
  simpa using discarded_bound x 0 K

lemma retained_nonneg (x y K : ℝ) : 0 ≤ retained x y K :=
  div_nonneg (integral_nonneg (fun _ => mul_nonneg (exp_pos _).le (exp_pos _).le)) (smooth_pos _).le

lemma retained_le (x y K : ℝ) : retained x y K ≤ exp |y| := by
  apply (le_add_of_nonneg_right (discarded_nonneg x y K)).trans
  rw [split_ratio,div_le_iff₀ (smooth_pos _)]
  simpa only [add_sub_cancel_left] using smooth_compare (x+y) x

#print axioms split_ratio
#print axioms retained_mass
end
end LongRunVariance.Symbol
