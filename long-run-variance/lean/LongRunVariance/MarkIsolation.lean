import LongRunVariance.MarkSet
import LongRunVariance.MarkLookup

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset
open scoped Classical
variable {n : ℕ} {R N L T : ℝ} {J : Mask n} {s : Fin (n+1) → ℤ} {r : Levels J}

def extended (T : ℝ) (p : Grouping R N L s r) := extendMask ⟨J,r⟩ (marks T p)

lemma mem_extended (T : ℝ) (p : Grouping R N L s r) (i : Fin (n+1)) :
    i ∈ jumps (extended T p) ↔ i ∈ jumps J ∨ i ∈ marks T p :=
  mem_extend _ _ _

lemma inside_front (hr : 0 < R) (T : ℝ) (p : Grouping R N L s r) (j : JumpSlot J)
    {k : Fin (n+1)} (a : k ∈ frontSlots J j.val) (b : k ∈ jumps (extended T p)) :
    ∃ q ∈ (p j).1.pieces, frontMark j q = k := by
  have g := ((mem_extended T p k).mp b).resolve_left (front_free a)
  rcases (mark_iff T p k).mp g with ⟨rfl,_⟩|⟨v,hv⟩
  · exact ((mem_front.mp a).1.not_ge (Fin.le_last _)).elim
  obtain ⟨q,hq,e⟩ := front_lookup hr T p j a hv
  exact ⟨q,hq,congrArg Prod.fst e⟩

lemma inside_back (hr : 0 < R) (T : ℝ) (p : Grouping R N L s r) (j : JumpSlot J)
    {k : Fin (n+1)} (a : k ∈ backSlots J j.val) (b : k ∈ jumps (extended T p)) :
    (k = Fin.last n ∧ (p j).2.pieces ≠ []) ∨ ∃ q ∈ (p j).2.pieces, backMark j q = k := by
  have g := ((mem_extended T p k).mp b).resolve_left (back_free a)
  obtain ⟨d,l⟩ := mem_back.mp a
  rcases (mark_iff T p k).mp g with ⟨e,i,h⟩|⟨v,hv⟩
  · obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil _ h
    have t : i = j := Subtype.ext (terminal_unique J i.property j.property (back_mark hr p i hq).1 l)
    subst i
    exact .inl ⟨e,h⟩
  obtain ⟨q,hq,e⟩ := back_lookup hr T p j l d.le hv
  exact .inr ⟨q,hq,congrArg Prod.fst e⟩

lemma front_isolated (hr : 0 < R) (T : ℝ) (p : Grouping R N L s r) (j : JumpSlot J)
    {q : Piece} (h : q ∈ (p j).1.pieces) {k : Fin (n+1)} (g : k ∈ jumps (extended T p))
    (hi : k.val < (frontMark j q).val+q.len) : k ≤ frontMark j q := by
  by_contra! a
  have v := front_size j
  have x := (p j).1.bounds hr h
  obtain ⟨e,f⟩ := front_mark hr p j h
  unfold frontBase at e
  have m : k ∈ frontSlots J j.val := mem_front.mpr ⟨by omega,
    fun i hi b => ((mem_front.mp f).2 i hi b).trans a⟩
  obtain ⟨z,hz,rfl⟩ := inside_front hr T p j m g
  have b := (front_mark hr p j hz).1
  unfold frontBase at b
  have d := (p j).1.bounds hr hz
  have t := (p j).1.unique h hz (k := z.start) (by omega) (by omega) le_rfl (by omega)
  subst z
  exact lt_irrefl _ a

lemma back_isolated (hr : 0 < R) (T : ℝ) (p : Grouping R N L s r) (j : JumpSlot J)
    {q : Piece} (h : q ∈ (p j).2.pieces) {k : Fin (n+1)} (g : k ∈ jumps (extended T p))
    (hi : k.val < (backMark j q).val+q.len) : k ≤ backMark j q := by
  by_contra! a
  obtain ⟨l,b,e⟩ := back_mark hr p j h
  have m := mem_back.mpr ⟨b.trans_lt a,l⟩
  rcases inside_back hr T p j m g with ⟨rfl,_⟩|⟨z,hz,rfl⟩
  · simp only [Fin.val_last] at hi
    omega
  have v := (back_mark hr p j hz).2.2
  have d := (p j).2.bounds hr hz
  have t := (p j).2.unique h hz (k := z.start+z.len-1)
    (by omega) (by omega) (by omega) (by omega)
  subst z
  exact lt_irrefl _ a

#print axioms front_isolated
#print axioms back_isolated
end
end LongRunVariance.Symbol.Propagation
