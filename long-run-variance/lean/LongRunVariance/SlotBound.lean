import LongRunVariance.SideBound
import LongRunVariance.RecordPartition
import LongRunVariance.GroupBound

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset
variable {n : ℕ} {J : Mask n} {s : Fin (n+1) → ℤ} {r : Levels J}
variable {R N L T C D : ℝ} {A : ℤ → ℝ}

def slotTest (ht : 1 ≤ T) (p : Grouping R N L s r) (j : JumpSlot J) :=
  jumpTest ht (shiftedRise (rise J s r j.val) (p j).1 (p j).2) (p j).1.residual (p j).2.residual

def slotScale (hr : 0 < R) (hn : 0 ≤ N) (hl : 0 < L) (le : N/L ≤ 1/(100*R))
    (A : ℤ → ℝ) (p : Grouping R N L s r) (j : JumpSlot J) :=
  (p j).1.scale hr hn hl le A * (p j).2.scale hr hn hl le A

def slotBase (p : Grouping R N L s r) (j : JumpSlot J) := (p j).1.base + (p j).2.base
def slotTravel (p : Grouping R N L s r) (j : JumpSlot J) := (p j).1.travel + (p j).2.travel

theorem slot_tests (hr : 0 < R) (hn : 0 ≤ N) (strip : Strip (onOdd A) R C)
    (ht : 1 ≤ T) (fam : FamilyBound (n+1) T L hr hn strip)
    (h : (jumps J).Nonempty) (p : Grouping R N L s r) :
    |∏ j, ((slotTest ht p j).value hr hn strip L).re| ≤ exp (1/2) := by
  let e := ((jumps J).orderIsoOfFin rfl).toEquiv
  rw [← e.prod_comp]
  apply test_upper
  apply fam
  rw [e.sum_comp (fun j => (slotTest ht p j).size)]
  apply le_trans _ (slot_count h)
  exact sum_le_sum fun j _ => Nat.add_le_add (p j).1.size (p j).2.size

theorem slot_scales (hr : 0 < R) (hn : 0 ≤ N) (hl : 0 < L) (le : N/L ≤ 1/(100*R))
    (hd : 0 ≤ D) (strip : Strip (onOdd A) R (exp D))
    (h : (jumps J).Nonempty) (p : Grouping R N L s r) :
    |∏ j, slotScale hr hn hl le A p j| ≤
      exp ((∑ j, slotBase p j)+(n+1:ℝ)*D-(∑ j, slotTravel p j)/(2*R)) := by
  let len (j : JumpSlot J) := (frontSlots J j.val).card+(backSlots J j.val).card
  have b : (∑ j, (len j:ℝ)) ≤ n+1 := by exact_mod_cast slot_count h
  apply le_trans _ (exp_le_exp.mpr (sub_le_sub (add_le_add le_rfl (mul_le_mul_of_nonneg_right b hd)) le_rfl))
  rw [sum_mul,Finset.sum_div,← sum_add_distrib,← sum_sub_distrib,exp_sum,abs_prod]
  apply prod_le_prod₀ (fun _ _ => abs_nonneg _)
  intro j _
  rw [slotScale,abs_mul]
  apply (mul_le_mul ((p j).1.scale_bound hr hn hl le hd strip)
    ((p j).2.scale_bound hr hn hl le hd strip) (abs_nonneg _) (exp_pos _).le).trans_eq
  rw [← exp_add,slotBase,slotTravel]
  simp only [len,Nat.cast_add]
  congr 1
  ring

#print axioms slot_tests
#print axioms slot_scales
end
end LongRunVariance.Symbol.Propagation
