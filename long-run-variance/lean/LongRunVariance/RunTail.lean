import LongRunVariance.Strip
import LongRunVariance.PairTest
import LongRunVariance.FreeEnd

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real
variable {m : ℕ} {a : ℤ → ℂ} {R C T : ℝ}

def endpoint (ls : Fin m → Layer) := propagate (pointMass 0) (List.ofFn ls)

lemma all_built {ls : Fin m → Layer} (built : ∀ i, Built a R (ls i)) :
    ∀ l ∈ List.ofFn ls, Built a R l := by
  intro l hl
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
  exact built i

theorem run_tail (hr : 0 < R) (hc : 0 ≤ C) (strip : Strip a R C)
    (ls : Fin m → Layer) (built : ∀ i, Built a R (ls i)) :
    TestTail R (C^m) (endpoint ls) := by
  intro i
  have g := strip_entry hr hc strip _ (all_built built) i
  rw [List.length_ofFn] at g
  apply g.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp,radius]
  exact div_le_div_of_nonneg_right (by linarith [abs_nonneg ((i:ℝ)/2)]) (by positivity)

theorem tilted_sum (hr : 0 < R) (strip : Strip a R C)
    (ls : Fin m → Layer) (built : ∀ i, Built a R (ls i))
    {u c : ℝ} (hu : |-u*c| ≤ 3/(4*R)) :
    Summable (fun i => endpoint ls i * (exp (-u*(c*((i:ℝ)/2))):ℂ)) := by
  obtain ⟨rs,g,b⟩ := shift_run hr strip hu _ (all_built built)
  have e := propagate_twist g (pointMass 0)
  rw [twist_zero] at e
  have s := (propagated rs b (show Summable (pointMass 0) from (hasSum_ite_eq _ _).summable)).1
  rw [e] at s
  apply s.congr
  intro i
  rw [endpoint,twist,factor,mul_assoc,mul_comm]

lemma scale_shift (hr : 0 < R) (ht : 0 < T) {c z : ℝ} (hc : |c| ≤ 1/T)
    {d : ℝ} (h : |z| ≤ T/(d*R)) : |z*c| ≤ 1/(d*R) := by
  rw [abs_mul]
  exact (mul_le_mul h hc (abs_nonneg _) ((abs_nonneg _).trans h)).trans_eq (by field_simp)

lemma pair_shift (ht : 0 < T) {c d : ℝ} (hc : |c| ≤ 1/T) (hd : |d| ≤ 1/T) (i j : ℤ) :
    |c*((i:ℝ)/2)+d*((j:ℝ)/2)| ≤ (radius i+radius j)/T := by
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_right hc (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hd (abs_nonneg _))).trans_eq (by unfold radius; ring)

#print axioms run_tail
#print axioms tilted_sum
end
end LongRunVariance.Symbol.Propagation
