import LongRunVariance.TestFamily
import LongRunVariance.Grouped

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset

variable {a : ℤ → ℂ} {R C T N L : ℝ} {n : ℕ}

def ProductForm (t : ℕ) (T L : ℝ) (hr : 0 < R) (hn : 0 ≤ N)
    (strip : Strip a R C) (w g : ℝ) :=
  ∃ (k : ℕ) (xs : Fin k → Test R T), (∑ i, (xs i).size) ≤ t ∧
    g = w * ∏ i, ((xs i).value hr hn strip L).re

theorem product_good {t : ℕ} {hr : 0 < R} {hn : 0 ≤ N} {strip : Strip a R C} {w g : ℝ}
    (family : FamilyBound t T L hr hn strip) (h : ProductForm t T L hr hn strip w g) :
    ∃ (m : ℕ) (f : Fin m → ℝ), (∑ j, |f j-1|) ≤ 1/2 ∧ g = w * ∏ j, f j := by
  obtain ⟨k,xs,le,eq⟩ := h
  exact ⟨k,fun i => ((xs i).value hr hn strip L).re,family k xs le,eq⟩

#print axioms product_good
end
end LongRunVariance.Symbol.Propagation
