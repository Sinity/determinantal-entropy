import LongRunVariance.SlotAnchor

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset
variable {n : ℕ} {J : Mask n} {r : Levels J}

lemma last_height (s : Fin (n+1) → ℤ) (y : Label n) :
    plateau y.1.val s y.2 (Fin.last n) = ending s := by
  let i := (jumps y.1.val).max' y.1.property
  have g : i ∈ jumps y.1.val := max'_mem _ _
  have b : ¬ later y.1.val i := by
    rintro ⟨k,hk,h⟩
    exact h.not_ge (le_max' _ _ hk)
  rw [plateau_same (Fin.le_last i) (fun k hk _ => le_max' _ _ hk),plateau_jump _ _ _ g]
  simp [levelAt,b,ending]

lemma after_anchor (s : Fin (n+1) → ℤ) (y : Label n) (pres : Preserves ⟨J,r⟩ y)
    (j : JumpSlot J) (k : Fin (n+1)) (e : k.val = j.val.val+(backSlots J j.val).card) :
    plateau y.1.val s y.2 k = plateau J s r j.val := by
  by_cases a : later J j.val
  · have g : backSlots J j.val = ∅ := by ext; simp [mem_back,a]
    rw [g,card_empty,add_zero] at e
    rw [Fin.ext e]
    exact keep_height s y pres _ j.property a
  rw [show k = Fin.last n from Fin.ext (e.trans (back_size j a)),last_height,
    plateau_jump _ _ _ j.property]
  simp [levelAt,a,ending]

theorem left_view (s : Fin (n+1) → ℤ) (y : Label n) (pres : Preserves ⟨J,r⟩ y)
    (j : JumpSlot J) (k : Fin (n+1)) (i : ℕ) (hi : i ≤ (frontSlots J j.val).card)
    (e : k.val+(frontSlots J j.val).card = j.val.val+i) :
    leftView s r y j i = (beforeLevel y.1.val s y.2 k:ℝ)/2 := by
  cases i with
  | zero => rw [before_anchor s y pres j k (by omega)]; rfl
  | succ i =>
    have g := front_rank j ⟨i,hi⟩
    simp only at g
    have pos : 0 < k.val := by omega
    have b : (forward j ⟨i,hi⟩).val = prevSlot k := by
      apply Fin.ext
      simp only [prevSlot]
      omega
    rw [before_prev _ _ _ k pos,leftView,view,dif_pos (show i < _ from hi),b]
    rfl

theorem right_view (s : Fin (n+1) → ℤ) (y : Label n) (pres : Preserves ⟨J,r⟩ y)
    (j : JumpSlot J) (k : Fin (n+1)) (i : ℕ) (hi : i ≤ (backSlots J j.val).card)
    (e : k.val+i = j.val.val+(backSlots J j.val).card) :
    rightView s r y j i = atHeight s y k := by
  cases i with
  | zero => rw [atHeight,after_anchor s y pres j k e]; rfl
  | succ i =>
    have g := back_rank j ⟨i,hi⟩
    simp only at g
    have b : prevSlot (reverseOrder j ⟨i,hi⟩).val = k := by
      apply Fin.ext
      simp only [prevSlot]
      omega
    rw [rightView,view,dif_pos (show i < _ from hi),b]

#print axioms left_view
#print axioms right_view
end
end LongRunVariance.Symbol.Propagation
