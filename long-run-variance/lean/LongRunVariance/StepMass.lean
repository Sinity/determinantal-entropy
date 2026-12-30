import LongRunVariance.OddLine

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real

def stepMass {R : ℝ} (hr : 1 ≤ R) (n : ℕ) (i : ℤ) :=
  (coeff (embedOdd i) (realLine hr n)).re

lemma mass_symmetric {R : ℝ} (hr : 1 ≤ R) (n : ℕ) (i : ℤ) :
    stepMass hr n (-i-1) = stepMass hr n i := by
  rw [stepMass,stepMass,show embedOdd (-i-1) = -embedOdd i by unfold embedOdd; ring,
    line_even_coeff]

theorem mass_coeff {R : ℝ} (hr : 1 ≤ R) (n : ℕ) (j : ℤ) :
    onOdd (stepMass hr n) j = coeff j (realLine hr n) := by
  rw [onOdd]
  split
  · rename_i h
    rw [stepMass,h,line_real_coeff]
  · rename_i h
    have e : j = j/2+j/2 := by unfold embedOdd at h; omega
    rw [e,line_half_coeff]

lemma twist_coeff {R θ : ℝ} (hr : 1 ≤ R) (n : ℕ) (hθ : |θ| ≤ 2/R) (j : ℤ) :
    twist θ (onOdd (stepMass hr n)) j = coeff j (symbolWave hr n hθ) := by
  rw [twist,mass_coeff,contour_shift]

#print axioms mass_symmetric
#print axioms mass_coeff
#print axioms twist_coeff
end
end LongRunVariance.Symbol.Propagation
