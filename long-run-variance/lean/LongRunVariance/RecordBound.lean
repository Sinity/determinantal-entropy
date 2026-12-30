import LongRunVariance.SlotBound
import LongRunVariance.ShiftProduct

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset
variable {n : ℕ} {J : Mask n} {s : Fin (n+1) → ℤ} {r : Levels J}
variable {R N L T C D η : ℝ} {A : ℤ → ℝ}

def recordBase (p : Grouping R N L s r) (h : (jumps J).Nonempty) :=
  Symbol.likelihood N L s ⟨⟨J,h⟩,r⟩ - (∑ j, sideCost N L s r j) + ∑ j, slotBase p j

def recordTravel (p : Grouping R N L s r) := ∑ j, slotTravel p j

lemma record_factors (hr : 0 < R) (hn : 0 ≤ N) (hl : 0 < L) (le : N/L ≤ 1/(100*R))
    (strip : Strip (onOdd A) R C) (ht : 1 ≤ T) (η : ℝ)
    (h : (jumps J).Nonempty) (p : Grouping R N L s r) :
    recordValue hr hn hl le strip ht η h s r p =
    broadProduct η T J (shifted p) *
      (exp (Symbol.likelihood N L s ⟨⟨J,h⟩,r⟩ - ∑ j, sideCost N L s r j) *
      ((∏ j, slotScale hr hn hl le A p j) * ∏ j, ((slotTest ht p j).value hr hn strip L).re)) := by
  rw [← shift_product ht,recordValue,rawScale,comparison_eq,← Real.exp_sum,sum_neg_distrib,
    sub_eq_add_neg,exp_add]
  simp only [pairValue,slotScale,slotTest,prod_mul_distrib]
  ac_rfl

theorem record_bound (hr : 0 < R) (hn : 0 ≤ N) (hl : 0 < L) (le : N/L ≤ 1/(100*R))
    (hd : 0 ≤ D) (strip : Strip (onOdd A) R (exp D)) (ht : 1 ≤ T)
    (fam : FamilyBound (n+1) T L hr hn strip) (he : 0 < η) (hu : η < 1)
    (h : (jumps J).Nonempty) (p : Grouping R N L s r) :
    |recordValue hr hn hl le strip ht η h s r p| ≤
      broadProduct η T J (shifted p) *
        exp (recordBase p h + ((n+1:ℝ)*D+1/2) - recordTravel p/(2*R)) := by
  have b : 0 ≤ broadProduct η T J (shifted p) :=
    prod_nonneg fun _ _ => (component_positive he hu ht _ _).le
  rw [record_factors,abs_mul,abs_of_nonneg b,abs_mul,abs_of_pos (exp_pos _),abs_mul]
  apply mul_le_mul_of_nonneg_left _ b
  apply (mul_le_mul_of_nonneg_left (mul_le_mul (slot_scales hr hn hl le hd strip h p)
    (slot_tests hr hn strip ht fam h p) (abs_nonneg _) (exp_pos _).le) (exp_pos _).le).trans_eq
  rw [← exp_add,← exp_add,recordBase,recordTravel]
  congr 1
  ring

#print axioms record_bound
end
end LongRunVariance.Symbol.Propagation
