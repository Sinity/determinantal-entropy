import LongRunVariance.BroadReplace
import LongRunVariance.RunTail

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset

lemma empty_endpoint (ls : Fin 0 → Layer) : endpoint ls = pointMass 0 := by
  simp [endpoint,propagate]

theorem empty_test (x : ℝ) (y : ℤ → ℤ → ℝ) (h : y 0 0 = 0) :
    broadTest (pointMass 0) (pointMass 0) x y = 1 := by
  rw [broadTest,tsum_eq_single (0,0)]
  · simp [testTerm,pointMass,ratio,h,(smooth_pos x).ne']
  rintro ⟨i,j⟩ ne
  by_cases a : i = 0
  · have k : j ≠ 0 := fun b => ne (by simp [a,b])
    simp [testTerm,pointMass,k]
  · simp [testTerm,pointMass,a]

theorem family_budget {m : ℕ} (f : Fin m → ℂ) (l : Fin m → ℕ) {t : ℝ} (ht : 0 < t)
    (total : ∑ i, (l i:ℝ) ≤ t) (zero : ∀ i, l i = 0 → f i = 1)
    (bd : ∀ i, 0 < l i → ‖f i-1‖ ≤ (l i:ℝ)/(2*t)) :
    ∑ i, |(f i).re-1| ≤ 1/2 := by
  have g (i) : |(f i).re-1| ≤ (l i:ℝ)/(2*t) := by
    by_cases h : l i = 0
    · simp [zero i h,h]
    have p := Complex.abs_re_le_norm (f i-1)
    rw [Complex.sub_re,Complex.one_re] at p
    exact p.trans (bd i (Nat.pos_of_ne_zero h))
  apply (sum_le_sum (fun i _ => g i)).trans
  rw [← sum_div]
  exact (div_le_div_of_nonneg_right total (by positivity)).trans_eq (by field_simp)

#print axioms empty_test
#print axioms family_budget
end
end LongRunVariance.Symbol.Propagation
