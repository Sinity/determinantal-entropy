import LongRunVariance.SlotProducts
import LongRunVariance.SlotHeights

namespace LongRunVariance.Symbol
noncomputable section
open Finset
variable {n : ℕ} {J : Mask n}

def prevSlot (i : Fin (n+1)) : Fin (n+1) := ⟨i.val-1,by omega⟩

lemma prev_succ (i : Fin n) : prevSlot i.succ = i.castSucc := by
  ext
  simp [prevSlot]

def assignedEdge (k : Fin (n+1)) (f : Fin (n+1) → ℝ) (i : Fin (n+1)) :=
  if i < k then f i else if k < i then f (prevSlot i) else 1

lemma assigned_product (k : Fin (n+1)) (f : Fin (n+1) → ℝ) :
    (∏ i : Fin n, f i.castSucc) = ∏ i, assignedEdge k f i := by
  rw [Fin.prod_univ_succAbove _ k,show assignedEdge k f k = 1 by simp [assignedEdge],one_mul]
  apply prod_congr rfl
  intro i _
  rcases lt_or_ge i.castSucc k with a|a
  · rw [Fin.succAbove_of_castSucc_lt _ _ a,assignedEdge,if_pos a]
  · have g : k < i.succ := lt_of_le_of_lt a Fin.castSucc_lt_succ
    rw [Fin.succAbove_of_le_castSucc _ _ a,assignedEdge,if_neg g.not_gt,if_pos g,prev_succ]

theorem arrival_product (h : (jumps J).Nonempty) (f : Fin (n+1) → ℝ)
    (fixed : ∀ i ∈ jumps J, later J i → f i = 1) :
    (∏ i : Fin n, f i.castSucc) = ∏ j : JumpSlot J,
      (∏ i, f (forward j i).val) * (∏ i, f (prevSlot (reverseOrder j i).val)) := by
  let k := (jumps J).max' h
  have hk : k ∈ jumps J := max'_mem _ _
  have g : (∏ i : JumpSlot J, assignedEdge k f i.val) = 1 := by
    apply prod_eq_one
    intro i _
    rcases (le_max' _ _ i.property : i.val ≤ k).eq_or_lt with a|a
    · simp [assignedEdge,a,k]
    · rw [assignedEdge,if_pos a,fixed i.val i.property ⟨k,hk,a⟩]
  rw [assigned_product k,split_slots J,g,one_mul,
    slot_product h]
  apply prod_congr rfl
  intro j _
  apply congrArg₂ (· * ·)
  · apply prod_congr rfl
    intro i _
    exact if_pos (lt_of_lt_of_le (mem_front.mp (forward j i).property).1 (le_max' _ _ j.property))
  · apply prod_congr rfl
    intro i _
    obtain ⟨a,b⟩ := mem_back.mp (reverseOrder j i).property
    have e : j.val = k := terminal_unique J j.property hk b (by
      rintro ⟨l,hl,p⟩; exact p.not_ge (le_max' _ _ hl))
    have p : k < (reverseOrder j i).val := lt_of_eq_of_lt e.symm a
    simp only [assignedEdge,if_neg p.not_gt,if_pos p]

#print axioms arrival_product
end
end LongRunVariance.Symbol
