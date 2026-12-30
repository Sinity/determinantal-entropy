import LongRunVariance.CutPath

namespace LongRunVariance.Symbol
noncomputable section
open Finset
variable {τ : ℝ} {a : ℤ → ℕ → ℝ} {b m : ℕ} {u : ℤ} {ps : List Piece}

lemma Traversal.range_bound (h : Traversal τ a b m u ps) :
    ∀ p ∈ ps, b ≤ p.start ∧ p.start+p.len ≤ b+m := by
  induction h with
  | done => simp
  | @cons b m u d ps hm tail ih =>
    let p := nextPiece τ a b m u d
    have le : p.len ≤ m := (first_hit τ (fun i => a u (b+i)) m).1.1
    intro q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · exact ⟨le_rfl,Nat.add_le_add_left le _⟩
    · obtain ⟨v,w⟩ := ih q hq
      change b+p.len ≤ q.start at v
      change q.start+q.len ≤ b+p.len+(m-p.len) at w
      omega

lemma Traversal.cover (h : Traversal τ a b m u ps) (k : ℕ) (lo : b ≤ k) (hi : k < b+m) :
    ∃ p ∈ ps, p.start ≤ k ∧ k < p.start+p.len := by
  induction h with
  | done => omega
  | @cons b m u d ps hm tail ih =>
    let p := nextPiece τ a b m u d
    by_cases q : k < b+p.len
    · exact ⟨p,List.mem_cons_self,lo,q⟩
    obtain ⟨x,hx,g⟩ := ih (le_of_not_gt q) (by omega)
    exact ⟨x,List.mem_cons_of_mem _ hx,g⟩

abbrev CutIndex (ps : List Piece) := Σ i : Fin ps.length, Fin (ps.get i).len

def cutSlot (h : Traversal τ a 0 m u ps) (x : CutIndex ps) : Fin m :=
  ⟨(ps.get x.1).start+x.2.val,by
    have p := (h.range_bound _ (List.get_mem ps x.1)).2
    omega⟩

theorem cut_bijective (h : Traversal τ a 0 m u ps) : Function.Bijective (cutSlot h) := by
  have count : Fintype.card (CutIndex ps) = Fintype.card (Fin m) := by
    rw [Fintype.card_sigma,Fintype.card_fin]
    simp only [Fintype.card_fin]
    have e : (∑ i, (ps.get i).len) = (ps.map Piece.len).sum := by
      rw [← List.sum_ofFn,← Function.comp_def,← List.map_ofFn,List.ofFn_get]
    exact e.trans h.lengths
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  refine ⟨?_,count⟩
  intro i
  obtain ⟨p,hp,l,r⟩ := h.cover i.val (Nat.zero_le _) (by omega)
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hp
  refine ⟨⟨j,⟨i.val-(ps.get j).start,by omega⟩⟩,?_⟩
  apply Fin.ext
  exact Nat.add_sub_of_le l

#print axioms cut_bijective
end
end LongRunVariance.Symbol
