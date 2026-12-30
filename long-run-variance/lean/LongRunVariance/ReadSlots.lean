import LongRunVariance.SlotEquiv

namespace LongRunVariance.Symbol
noncomputable section
open Finset
variable {n : ℕ} {J : Mask n}

def forward (j : JumpSlot J) := (frontSlots J j.val).orderIsoOfFin rfl
def reverseSlot (j : JumpSlot J) := (backSlots J j.val).orderIsoOfFin rfl

def reflectStep : ℤ ≃ ℤ where
  toFun i := -i-1
  invFun i := -i-1
  left_inv i := by dsimp; omega
  right_inv i := by dsimp; omega

abbrev StepPair (j : JumpSlot J) :=
  (Fin (frontSlots J j.val).card → ℤ) × (Fin (backSlots J j.val).card → ℤ)

def pairRead (j : JumpSlot J) : (RunIndex j → ℤ) ≃ StepPair j :=
  (Equiv.sumArrowEquivProdArrow _ _ _).trans (Equiv.prodCongr
    ((forward j).toEquiv.symm.arrowCongr (Equiv.refl ℤ))
    (((reverseSlot j).toEquiv.symm.trans Fin.revPerm).arrowCongr reflectStep))

def readSlots (h : (jumps J).Nonempty) : Free J ≃ ∀ j : JumpSlot J, StepPair j :=
  ((slotEquiv h).symm.arrowCongr (Equiv.refl ℤ)).trans
    ((Equiv.piCurry (fun (j : JumpSlot J) (_ : RunIndex j) => ℤ)).trans
      (Equiv.piCongrRight pairRead))

lemma read_left (h : (jumps J).Nonempty) (f : Free J) (j : JumpSlot J)
    (i : Fin (frontSlots J j.val).card) :
    (readSlots h f j).1 i = f ⟨(forward j i).val,front_free (forward j i).property⟩ := rfl

lemma read_right (h : (jumps J).Nonempty) (f : Free J) (j : JumpSlot J)
    (i : Fin (backSlots J j.val).card) :
    (readSlots h f j).2 i = -f ⟨(reverseSlot j i.rev).val,back_free (reverseSlot j i.rev).property⟩-1 := rfl

#print axioms readSlots
#print axioms read_right
end
end LongRunVariance.Symbol
