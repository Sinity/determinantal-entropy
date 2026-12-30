import LongRunVariance.CutSlots

namespace LongRunVariance.Symbol
noncomputable section
variable {τ : ℝ} {a : ℤ → ℕ → ℝ} {b m : ℕ} {u : ℤ} {ps : List Piece}

lemma Traversal.positive (ht : 0 < τ) (t : Traversal τ a b m u ps) :
    ∀ p ∈ ps, 0 < p.len := by
  induction t with
  | done => simp
  | @cons b m u d ps hm _ ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl|e
    · exact cut_positive ht _ hm
    · exact ih p e

theorem Traversal.disjoint (t : Traversal τ a b m u ps) {p q : Piece}
    (hp : p ∈ ps) (hq : q ∈ ps) :
    p = q ∨ p.start+p.len ≤ q.start ∨ q.start+q.len ≤ p.start := by
  induction t with
  | done => simp at hp
  | @cons b m u d ps hm tail ih =>
    rcases List.mem_cons.mp hp with rfl|e <;> rcases List.mem_cons.mp hq with rfl|f
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (tail.range_bound _ f).1)
    · exact Or.inr (Or.inr (tail.range_bound _ e).1)
    · exact ih e f

lemma Traversal.unique_at (t : Traversal τ a b m u ps) {p q : Piece} {k : ℕ}
    (hp : p ∈ ps) (hq : q ∈ ps)
    (lo : p.start ≤ k) (hi : k < p.start+p.len)
    (lo' : q.start ≤ k) (hi' : k < q.start+q.len) : p = q := by
  rcases t.disjoint hp hq with e|e|e
  · exact e
  · omega
  · omega

def pieceAt (ps : List Piece) (k : ℕ) : Piece := by
  classical
  exact if h : ∃ p ∈ ps, p.start ≤ k ∧ k < p.start+p.len then h.choose else ⟨0,0,0,0⟩

lemma Traversal.at_eq (t : Traversal τ a b m u ps) {p : Piece} (hp : p ∈ ps) {k : ℕ}
    (lo : p.start ≤ k) (hi : k < p.start+p.len) : pieceAt ps k = p := by
  have h : ∃ q ∈ ps, q.start ≤ k ∧ k < q.start+q.len := ⟨p,hp,lo,hi⟩
  rw [pieceAt,dif_pos h]
  exact t.unique_at h.choose_spec.1 hp h.choose_spec.2.1 h.choose_spec.2.2 lo hi

#print axioms Traversal.at_eq
end
end LongRunVariance.Symbol
