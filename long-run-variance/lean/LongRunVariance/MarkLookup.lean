import LongRunVariance.SlotMarks

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset
open scoped Classical
variable {n : ℕ} {R N L T : ℝ} {J : Mask n} {s : Fin (n+1) → ℤ} {r : Levels J}

def lookup (T : ℝ) (p : Grouping R N L s r) (i : Fin (n+1)) :=
  if h : ∃ v, (i,v) ∈ entries T p then h.choose else 0

lemma lookup_mem (T : ℝ) (p : Grouping R N L s r) (i : Fin (n+1))
    (h : ∃ v, (i,v) ∈ entries T p) : (i,lookup T p i) ∈ entries T p := by
  rw [lookup,dif_pos h]
  exact h.choose_spec

lemma front_lookup (hr : 0 < R) (T : ℝ) (p : Grouping R N L s r) (j : JumpSlot J)
    {i : Fin (n+1)} (a : i ∈ frontSlots J j.val) {v : ℝ} (e : (i,v) ∈ entries T p) :
    ∃ q ∈ (p j).1.pieces, frontEntry T p j q = (i,v) := by
  obtain ⟨k,⟨q,hq,h⟩|⟨q,hq,h⟩⟩ := (mem_entries T p _).mp e
  · have b := (front_mark hr p k hq).2
    have d : frontMark k q = i := congrArg Prod.fst h
    rw [d] at b
    have g : k = j := Subtype.ext (front_unique k.property j.property b a)
    subst k
    exact ⟨q,hq,h⟩
  · obtain ⟨g,b,_⟩ := back_mark hr p k hq
    have d : backMark k q = i := congrArg Prod.fst h
    rw [d] at b
    exact (g ⟨j.val,j.property,b.trans_lt (mem_front.mp a).1⟩).elim

lemma back_lookup (hr : 0 < R) (T : ℝ) (p : Grouping R N L s r) (j : JumpSlot J)
    {i : Fin (n+1)} (last : ¬ later J j.val) (a : j.val ≤ i) {v : ℝ}
    (e : (i,v) ∈ entries T p) :
    ∃ q ∈ (p j).2.pieces, backEntry T p j q = (i,v) := by
  obtain ⟨k,⟨q,hq,h⟩|⟨q,hq,h⟩⟩ := (mem_entries T p _).mp e
  · have b := (front_mark hr p k hq).2
    have d : frontMark k q = i := congrArg Prod.fst h
    rw [d] at b
    exact (last ⟨k.val,k.property,a.trans_lt (mem_front.mp b).1⟩).elim
  · have g : k = j := Subtype.ext (terminal_unique J k.property j.property
      (back_mark hr p k hq).1 last)
    subst k
    exact ⟨q,hq,h⟩

theorem front_value (hr : 0 < R) (T : ℝ) (p : Grouping R N L s r) (j : JumpSlot J)
    {q : Piece} (hq : q ∈ (p j).1.pieces) :
    lookup T p (frontMark j q) = (frontEntry T p j q).2 := by
  have a := front_mark hr p j hq
  have h : frontEntry T p j q ∈ entries T p :=
    (mem_entries T p _).mpr ⟨j,.inl ⟨q,hq,rfl⟩⟩
  obtain ⟨z,hz,g⟩ := front_lookup hr T p j a.2 (lookup_mem T p _ ⟨_,h⟩)
  have e : frontMark j z = frontMark j q := congrArg Prod.fst g
  have b := (front_mark hr p j hz).1
  rw [e,a.1] at b
  have l := (p j).1.bounds hr hq
  have m := (p j).1.bounds hr hz
  have t := (p j).1.unique hz hq (k := q.start) (by omega) (by omega) le_rfl (by omega)
  subst z
  exact (congrArg Prod.snd g).symm

theorem back_value (hr : 0 < R) (T : ℝ) (p : Grouping R N L s r) (j : JumpSlot J)
    {q : Piece} (hq : q ∈ (p j).2.pieces) :
    lookup T p (backMark j q) = (backEntry T p j q).2 := by
  obtain ⟨last,a,b⟩ := back_mark hr p j hq
  have h : backEntry T p j q ∈ entries T p :=
    (mem_entries T p _).mpr ⟨j,.inr ⟨q,hq,rfl⟩⟩
  obtain ⟨z,hz,g⟩ := back_lookup hr T p j last a (lookup_mem T p _ ⟨_,h⟩)
  have e : backMark j z = backMark j q := congrArg Prod.fst g
  have d := (back_mark hr p j hz).2.2
  rw [e] at d
  have l := (p j).2.bounds hr hq
  have m := (p j).2.bounds hr hz
  have t := (p j).2.unique hz hq (k := q.start+q.len-1)
    (by omega) (by omega) (by omega) (by omega)
  subst z
  exact (congrArg Prod.snd g).symm

#print axioms front_value
#print axioms back_value
end
end LongRunVariance.Symbol.Propagation
