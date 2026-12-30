import LongRunVariance.RunSlots
import Mathlib.Data.Finset.Sort

namespace LongRunVariance.Symbol
noncomputable section
open Finset
variable {n : ℕ} {J : Mask n}

abbrev RunIndex (j : JumpSlot J) := ↥(frontSlots J j.val) ⊕ ↥(backSlots J j.val)

def locate : (Σ j : JumpSlot J, RunIndex j) → FreeSlot J
  | ⟨_,.inl i⟩ => ⟨i.val,front_free i.property⟩
  | ⟨_,.inr i⟩ => ⟨i.val,back_free i.property⟩

lemma locate_inj : Function.Injective (locate (J := J)) := by
  rintro ⟨j,a|a⟩ ⟨k,b|b⟩ e <;> have p := congrArg Subtype.val e <;>
    change a.val = b.val at p
  · have eq : j = k := Subtype.ext (front_unique j.property k.property a.property (p.symm ▸ b.property))
    subst k
    rw [show a = b from Subtype.ext p]
  · exact (front_back j.property a.property (show a.val ∈ backSlots J k.val by rw [p]; exact b.property)).elim
  · exact (front_back k.property b.property (show b.val ∈ backSlots J j.val by rw [← p]; exact a.property)).elim
  · have eq : j = k := Subtype.ext (terminal_unique J j.property k.property
      (mem_back.mp a.property).2 (mem_back.mp b.property).2)
    subst k
    rw [show a = b from Subtype.ext p]

def slotEquiv (h : (jumps J).Nonempty) : (Σ j : JumpSlot J, RunIndex j) ≃ FreeSlot J :=
  Equiv.ofBijective locate ⟨locate_inj,by
    intro i
    obtain ⟨j,a|b⟩ := slot_cover h i
    · exact ⟨⟨j,.inl ⟨i.val,a⟩⟩,rfl⟩
    · exact ⟨⟨j,.inr ⟨i.val,b⟩⟩,rfl⟩⟩

theorem slot_count (h : (jumps J).Nonempty) :
    (∑ j : JumpSlot J, ((frontSlots J j.val).card+(backSlots J j.val).card)) ≤ n+1 := by
  have g := Fintype.card_congr (slotEquiv h)
  rw [Fintype.card_sigma] at g
  simp only [RunIndex,Fintype.card_sum,Fintype.card_coe] at g
  rw [g]
  exact (Fintype.card_le_of_injective (fun i : FreeSlot J => i.val) Subtype.val_injective).trans_eq
    (Fintype.card_fin _)

#print axioms slotEquiv
#print axioms slot_count
end
end LongRunVariance.Symbol
