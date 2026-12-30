import LongRunVariance.SlotMarks

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset
open scoped Classical
variable {n : ℕ} {R N L T : ℝ} {J : Mask n} {s : Fin (n+1) → ℤ} {r : Levels J}

def closeBack (p : Grouping R N L s r) := ∃ j : JumpSlot J, (p j).2.pieces ≠ []

def marks (T : ℝ) (p : Grouping R N L s r) :=
  let I := ((entries T p).map Prod.fst).toFinset
  if closeBack p then insert (Fin.last n) I else I

lemma mark_iff (T : ℝ) (p : Grouping R N L s r) (i : Fin (n+1)) :
    i ∈ marks T p ↔ (i = Fin.last n ∧ closeBack p) ∨ ∃ v, (i,v) ∈ entries T p := by
  by_cases a : closeBack p <;> simp [marks,a,List.mem_map]

lemma marks_card (hr : 0 < R) (T : ℝ) (p : Grouping R N L s r) :
    (marks T p).card ≤ (allDeltas (recordCode hr p)).length+1 := by
  have b := List.toFinset_card_le ((entries T p).map Prod.fst)
  rw [List.length_map,entries_length,← (slot_counts hr p).2] at b
  unfold marks
  dsimp only
  split
  · exact (card_insert_le _ _).trans (Nat.add_le_add_right b _)
  · exact b.trans (Nat.le_succ _)

lemma marks_nonempty (hr : 0 < R) (T : ℝ) (p : Grouping R N L s r)
    (bad : ¬ GoodLevels R N L s r) : (marks T p).Nonempty := by
  by_contra g
  apply bad
  intro j
  constructor
  · apply ((p j).1.pieces_empty hr).mp
    by_contra e
    obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil _ e
    have m := (mem_entries T p (frontEntry T p j q)).mpr ⟨j,.inl ⟨q,hq,rfl⟩⟩
    exact g ⟨frontMark j q,(mark_iff T p _).mpr (.inr ⟨_,m⟩)⟩
  · apply ((p j).2.pieces_empty hr).mp
    by_contra e
    exact g ⟨Fin.last n,(mark_iff T p _).mpr (.inl ⟨rfl,j,e⟩)⟩

lemma front_mark_mem (T : ℝ) (p : Grouping R N L s r) (j : JumpSlot J)
    {q : Piece} (hq : q ∈ (p j).1.pieces) : frontMark j q ∈ marks T p :=
  (mark_iff T p _).mpr (.inr ⟨(frontEntry T p j q).2,
    (mem_entries T p _).mpr ⟨j,.inl ⟨q,hq,rfl⟩⟩⟩)

lemma back_mark_mem (T : ℝ) (p : Grouping R N L s r) (j : JumpSlot J)
    {q : Piece} (hq : q ∈ (p j).2.pieces) : backMark j q ∈ marks T p :=
  (mark_iff T p _).mpr (.inr ⟨(backEntry T p j q).2,
    (mem_entries T p _).mpr ⟨j,.inr ⟨q,hq,rfl⟩⟩⟩)

#print axioms marks_nonempty
#print axioms marks_card
end
end LongRunVariance.Symbol.Propagation
