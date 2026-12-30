import LongRunVariance.LowerBound
import LongRunVariance.Reduction

namespace LongRunVariance

theorem attained_lower {B : ℝ} (hb : 1/2 ≤ B) :
    IsLeast (rates B) (m B) ∧ 1 / (384 * B ^ 2) ≤ m B :=
  ⟨minimum hb,lower_of_bounded (by linarith) (minimum hb).1⟩

theorem main_of_raw {C : ℝ} {N : ℕ} (hc : 1 ≤ C) (h : RawExamples C N) :
    MainStatement :=
  of_examples lower_of_bounded (by linarith : 1 ≤ 2*C) (of_raw hc h)

#print axioms lower
#print axioms lower_of_bounded
#print axioms attained_lower
#print axioms main_of_raw
end LongRunVariance
