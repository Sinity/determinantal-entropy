import LongRunVariance.PieceFacts
import LongRunVariance.SlotAnchor

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset
open scoped Classical
variable {n : ℕ} {R N L T : ℝ} {J : Mask n} {s : Fin (n+1) → ℤ} {r : Levels J}

def frontBase (j : JumpSlot J) := j.val.val-(frontSlots J j.val).card
def frontMark (j : JumpSlot J) (q : Piece) : Fin (n+1) :=
  ⟨min (frontBase j+q.start) n,by omega⟩
def backMark (_j : JumpSlot J) (q : Piece) : Fin (n+1) :=
  ⟨n-(q.start+q.len),by omega⟩

def frontEntry (T : ℝ) (p : Grouping R N L s r) (j : JumpSlot J) (q : Piece) :=
  (frontMark j q,pieceProposal N L T (1/(100*R)) (padData (leftData s j)) q)
def backEntry (T : ℝ) (p : Grouping R N L s r) (j : JumpSlot J) (q : Piece) :=
  (backMark j q,pieceProposal N L T (1/(100*R)) (padData (rightData s j)) q)

def entries (T : ℝ) (p : Grouping R N L s r) :=
  (slotList J).flatMap fun j =>
    ((p j).1.pieces.map (frontEntry T p j)) ++ ((p j).2.pieces.map (backEntry T p j))

lemma entries_length (T : ℝ) (p : Grouping R N L s r) :
    (entries T p).length = ∑ j, slotPieces p j := by
  rw [entries,← sum_slots]
  induction slotList J with
  | nil => simp
  | cons j js ih =>
    rw [List.flatMap_cons,List.length_append,ih]
    simp [slotPieces]

lemma mem_entries (T : ℝ) (p : Grouping R N L s r) (x : Fin (n+1) × ℝ) :
    x ∈ entries T p ↔ ∃ j : JumpSlot J,
      (∃ q ∈ (p j).1.pieces, frontEntry T p j q = x) ∨
      (∃ q ∈ (p j).2.pieces, backEntry T p j q = x) := by
  simp [entries,List.mem_flatMap,slot_mem]

lemma front_mark (hr : 0 < R) (p : Grouping R N L s r) (j : JumpSlot J) {q : Piece}
    (h : q ∈ (p j).1.pieces) :
    (frontMark j q).val = frontBase j+q.start ∧ frontMark j q ∈ frontSlots J j.val := by
  obtain ⟨a,b⟩ := (p j).1.bounds hr h
  let i : Fin (frontSlots J j.val).card := ⟨q.start,by omega⟩
  have g := front_rank j i
  have e : i.val = q.start := rfl
  have t := front_size j
  have k : (frontMark j q).val = frontBase j+q.start := by
    simp only [frontMark,frontBase]; omega
  have z : frontMark j q = (forward j i).val := Fin.ext (by unfold frontBase at k; omega)
  exact ⟨k,z.symm ▸ (forward j i).property⟩

lemma back_mark (hr : 0 < R) (p : Grouping R N L s r) (j : JumpSlot J) {q : Piece}
    (h : q ∈ (p j).2.pieces) :
    ¬ later J j.val ∧ j.val ≤ backMark j q ∧ (backMark j q).val + q.start+q.len = n := by
  obtain ⟨a,b⟩ := (p j).2.bounds hr h
  have g : ¬ later J j.val := by
    intro m
    have e : backSlots J j.val = ∅ := by ext; simp [mem_back,m]
    rw [e,card_empty] at b
    omega
  have t := back_size j g
  refine ⟨g,?_⟩
  simp only [Fin.le_def,backMark]
  omega

#print axioms front_mark
#print axioms back_mark
end
end LongRunVariance.Symbol.Propagation
