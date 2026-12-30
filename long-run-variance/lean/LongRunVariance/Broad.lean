import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.Linarith

noncomputable section
namespace LongRunVariance.Symbol
open Real MeasureTheory Filter

def bump (x t : ℝ) := exp (-|x-t| - t^2/2)
def smooth (x : ℝ) := ∫ t, bump x t
def major (t : ℝ) := exp (|t|-t^2/2)

lemma major_int : Integrable major := by
  apply ((integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/4)).const_mul (exp 1)).mono'
  · unfold major; fun_prop
  · refine Eventually.of_forall fun t => ?_
    rw [major,Real.norm_eq_abs,abs_of_pos (exp_pos _),← exp_add]
    apply exp_le_exp.mpr
    nlinarith [sq_nonneg (|t|-2),sq_abs t]

lemma bump_bound (x t : ℝ) : bump x t ≤ exp (-|x|) * major t := by
  rw [bump,major,← exp_add,exp_le_exp]
  linarith [abs_sub_abs_le_abs_sub x t]

lemma bump_int (x : ℝ) : Integrable (bump x) := by
  apply (major_int.const_mul (exp (-|x|))).mono'
  · unfold bump; fun_prop
  · refine Eventually.of_forall fun t => ?_
    rw [Real.norm_eq_abs,abs_of_pos (show 0 < bump x t from exp_pos _)]
    exact bump_bound x t

lemma smooth_pos (x : ℝ) : 0 < smooth x := by
  rw [smooth,integral_pos_iff_support_of_nonneg (f := bump x) (fun _ => (exp_pos _).le) (bump_int x)]
  rw [show Function.support (bump x) = Set.univ by
    ext t; simp [Function.mem_support,bump,(exp_pos _).ne']]
  exact isOpen_univ.measure_pos volume Set.univ_nonempty

lemma smooth_even (x : ℝ) : smooth (-x) = smooth x := by
  unfold smooth
  rw [← integral_neg_eq_self (bump (-x))]
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  change bump (-x) (-t) = bump x t
  simp only [bump,show -x - -t = -(x-t) by ring,abs_neg,neg_sq]

theorem smooth_compare (x y : ℝ) : smooth x ≤ exp |x-y| * smooth y := by
  rw [smooth,smooth,← integral_const_mul]
  apply integral_mono (bump_int _) ((bump_int _).const_mul _)
  intro t
  change bump x t ≤ exp |x-y| * bump y t
  rw [bump,bump,← exp_add,exp_le_exp]
  linarith [abs_sub_le y x t,abs_sub_comm y x]

theorem smooth_bounds (x : ℝ) :
    exp (-|x|)*smooth 0 ≤ smooth x ∧ smooth x ≤ exp (-|x|)*(∫ t, major t) := by
  constructor
  · have g := smooth_compare 0 x
    rw [zero_sub,abs_neg] at g
    have h := mul_le_mul_of_nonneg_left g (exp_pos (-|x|)).le
    rwa [← mul_assoc,← exp_add,neg_add_cancel,exp_zero,one_mul] at h
  · rw [smooth,← integral_const_mul]
    exact integral_mono (bump_int _) (major_int.const_mul _) (bump_bound x)

#print axioms smooth_bounds
#print axioms smooth_even
end LongRunVariance.Symbol
