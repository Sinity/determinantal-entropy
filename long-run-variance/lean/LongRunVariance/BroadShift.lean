import LongRunVariance.Broad

namespace LongRunVariance.Symbol
noncomputable section
open Real MeasureTheory Filter

def envelope (t : ℝ) := exp (2*|t|-t^2/2)
def shiftedBump (x y t : ℝ) := bump x t * exp (-t*y-y^2/2)

lemma envelope_int : Integrable envelope := by
  apply ((integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/4)).const_mul (exp 4)).mono'
  · unfold envelope; fun_prop
  · refine Eventually.of_forall fun t => ?_
    rw [envelope,Real.norm_eq_abs,abs_of_pos (exp_pos _),← exp_add]
    apply exp_le_exp.mpr
    linarith [sq_nonneg (|t|-4),sq_abs t]

lemma shift_bump (x y t : ℝ) : shiftedBump x y t = bump (x+y) (t+y) := by
  rw [shiftedBump,bump,bump,← exp_add,add_sub_add_right_eq_sub]
  congr 1
  ring

lemma shifted_int (x y : ℝ) : Integrable (shiftedBump x y) := by
  simp_rw [show shiftedBump x y = fun t => bump (x+y) (t+y) from funext (shift_bump x y)]
  exact (bump_int _).comp_add_right _

theorem mixture_ratio (x y : ℝ) :
    (∫ t, shiftedBump x y t / smooth x) = smooth (x+y)/smooth x := by
  rw [integral_div]
  simp_rw [shift_bump]
  rw [integral_add_right_eq_self]
  rfl

/-- An exponential moment after translating by y bounds both the
central and distant endpoint cases in a single inequality. -/
lemma discarded_point (x y t K : ℝ) (h : K ≤ |t|) :
    shiftedBump x y t ≤ exp (-|x| - K + 2*|y|) * envelope (t+y) := by
  rw [shift_bump,bump,envelope,← exp_add,exp_le_exp,add_sub_add_right_eq_sub]
  have u : |t| ≤ |t+y|+|y| := by
    simpa using abs_sub (t+y) y
  linarith [abs_sub_abs_le_abs_sub x t]

#print axioms mixture_ratio
#print axioms discarded_point
end
end LongRunVariance.Symbol
