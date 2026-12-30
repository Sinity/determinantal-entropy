import LongRunVariance.BroadShift

namespace LongRunVariance.Symbol
noncomputable section
open Real MeasureTheory Set

def discardC := (∫ t, envelope t) / smooth 0

def discarded (x y K : ℝ) :=
  (∫ t in {t : ℝ | K ≤ |t|}, shiftedBump x y t) / smooth x

lemma discardC_nonneg : 0 ≤ discardC :=
  div_nonneg (integral_nonneg (fun _ => (exp_pos _).le)) (smooth_pos _).le

lemma discarded_nonneg (x y K : ℝ) : 0 ≤ discarded x y K :=
  div_nonneg (integral_nonneg (fun _ => mul_nonneg (exp_pos _).le (exp_pos _).le)) (smooth_pos _).le

theorem discarded_bound (x y K : ℝ) :
    discarded x y K ≤ discardC * exp (-K+2*|y|) := by
  let S := {t : ℝ | K ≤ |t|}
  let c := exp (-|x|-K+2*|y|)
  have g : Integrable (fun t => c*envelope (t+y)) :=
    (envelope_int.comp_add_right y).const_mul c
  have sm : MeasurableSet S := measurableSet_le measurable_const (continuous_abs.measurable)
  have a : (∫ t in S, shiftedBump x y t) ≤ ∫ t, c*envelope (t+y) := by
    apply le_trans (b := ∫ t in S, c*envelope (t+y))
    · exact setIntegral_mono_on (shifted_int _ _).integrableOn g.integrableOn sm
        (fun t ht => discarded_point x y t K ht)
    · exact setIntegral_le_integral g (ae_of_all _ fun _ =>
        mul_nonneg (exp_pos _).le (exp_pos _).le)
  rw [integral_const_mul,integral_add_right_eq_self envelope] at a
  have u : 0 ≤ c*(∫ t, envelope t) :=
    mul_nonneg (exp_pos _).le (integral_nonneg fun _ => (exp_pos _).le)
  apply (div_le_div₀ u a (mul_pos (exp_pos _) (smooth_pos _)) (smooth_bounds x).1).trans_eq
  rw [show c = exp (-|x|)*exp (-K+2*|y|) by rw [← exp_add]; unfold c; congr 1; ring]
  unfold discardC
  field_simp

#print axioms discarded_bound
end
end LongRunVariance.Symbol
