import LongRunVariance.MarkIsolation

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset
open scoped Classical
variable {n : ℕ} {R N L T : ℝ} {J : Mask n} {s : Fin (n+1) → ℤ} {r : Levels J}

def marked (T : ℝ) (p : Grouping R N L s r) (ne : (marks T p).Nonempty) :=
  insertImage ⟨J,r⟩ (marks T p) ne (fun i => align i (lookup T p i))

lemma front_height_mark (hr : 0 < R) (T : ℝ) (p : Grouping R N L s r)
    (ne : (marks T p).Nonempty) (j : JumpSlot J) {q : Piece} (hq : q ∈ (p j).1.pieces) :
    atHeight s (marked T p ne) (frontMark j q) =
      aligned (frontMark j q) (frontEntry T p j q).2 := by
  have a := (front_mark hr p j hq).2
  have g := (mem_extended T p _).mpr (.inr (front_mark_mem T p j hq))
  have b : later (extended T p) (frontMark j q) :=
    ⟨j.val,(mem_extended T p _).mpr (.inl j.property),(mem_front.mp a).1⟩
  have e := inserted_level (⟨J,r⟩ : Source n) (marks T p) ne (fun i => align i (lookup T p i))
    s (frontMark j q) g (.inl (front_free a)) b
  rw [atHeight,marked,e,front_value hr T p j hq]
  rfl

lemma back_height_mark (hr : 0 < R) (T : ℝ) (p : Grouping R N L s r)
    (ne : (marks T p).Nonempty) (j : JumpSlot J) {q : Piece} (hq : q ∈ (p j).2.pieces) :
    atHeight s (marked T p ne) (backMark j q) =
      aligned (backMark j q) (backEntry T p j q).2 := by
  obtain ⟨last,a,b⟩ := back_mark hr p j hq
  have pos := (p j).2.bounds hr hq
  have g := (mem_extended T p _).mpr (.inr (back_mark_mem T p j hq))
  have l : Fin.last n ∈ marks T p :=
    (mark_iff T p _).mpr (.inl ⟨rfl,j,by intro u; rw [u] at hq; simp at hq⟩)
  have late : later (extended T p) (backMark j q) :=
    ⟨Fin.last n,(mem_extended T p _).mpr (.inr l),show (backMark j q).val < n by omega⟩
  have old : ¬ later J (backMark j q) := by
    rintro ⟨i,hi,h⟩
    exact last ⟨i,hi,a.trans_lt h⟩
  have e := inserted_level (⟨J,r⟩ : Source n) (marks T p) ne (fun i => align i (lookup T p i))
    s (backMark j q) g (.inr old) late
  rw [atHeight,marked,e,back_value hr T p j hq]
  rfl

#print axioms front_height_mark
#print axioms back_height_mark
end
end LongRunVariance.Symbol.Propagation
