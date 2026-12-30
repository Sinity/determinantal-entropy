import LongRunVariance.RecordPartition
import LongRunVariance.GroupPrice

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset
open scoped Classical
variable {n : ℕ} {J : Mask n} {s : Fin (n+1) → ℤ} {r : Levels J}
variable {R N L T : ℝ}

def shifted (p : Grouping R N L s r) (i : Fin (n+1)) :=
  if h : i ∈ jumps J then shiftedRise (rise J s r i) (p ⟨i,h⟩).1 (p ⟨i,h⟩).2
  else rise J s r i

theorem shift_product (ht : 1 ≤ T) (η : ℝ) (p : Grouping R N L s r) :
    broadProduct η T J (rise J s r) *
      (∏ j : JumpSlot J, jumpRatio T (rise J s r j.val) (p j).1.offset (p j).2.offset) =
      broadProduct η T J (shifted p) := by
  let f (i) := component η (fun _ => 1) (halfBroad T) (J i) (rise J s r i)
  let g (i) := component η (fun _ => 1) (halfBroad T) (J i) (shifted p i)
  have a (i : FreeSlot J) : g i.val = f i.val := by
    simp only [f,g,shifted,dif_neg i.property]
  have b (j : JumpSlot J) : g j.val =
      f j.val * jumpRatio T (rise J s r j.val) (p j).1.offset (p j).2.offset := by
    have m := (mem_filter.mp j.property).2
    simp only [f,g,shifted,dif_pos j.property,Subtype.coe_eta,component,m,ite_true,
      jumpRatio,shiftedRise,mul_assoc,mul_div_cancel₀ _ (halfBroad_pos ht _).ne']
  rw [broadProduct,broadProduct,split_slots J f,split_slots J g]
  simp_rw [a,b]
  rw [prod_mul_distrib]
  ac_rfl

#print axioms shift_product
end
end LongRunVariance.Symbol.Propagation
