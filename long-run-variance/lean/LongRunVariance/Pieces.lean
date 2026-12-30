import LongRunVariance.Crossing

namespace LongRunVariance.Symbol
noncomputable section

structure Piece where
  start : ℕ
  len : ℕ
  level : ℤ
  delta : ℤ

variable (τ : ℝ) (scoreAt : ℤ → ℕ → ℝ)

def Piece.active (p : Piece) : Prop :=
  τ ≤ |running (fun i => scoreAt p.level (p.start+i)) p.len|

def nextPiece (b m : ℕ) (u d : ℤ) : Piece :=
  ⟨b,cutLength τ (fun i => scoreAt u (b+i)) m,u,d⟩

/-- Slot order is supplied by scoreAt, so the same replay relation
works in both directions. The choice of length never uses the displacement. -/
inductive Traversal : ℕ → ℕ → ℤ → List Piece → Prop
  | done (b u) : Traversal b 0 u []
  | cons {b m u d ps} (hm : 0 < m)
      (tail : Traversal (b+(nextPiece τ scoreAt b m u d).len)
        (m-(nextPiece τ scoreAt b m u d).len) (u+d) ps) :
      Traversal b m u (nextPiece τ scoreAt b m u d :: ps)

variable {τ scoreAt}

theorem Traversal.replay {b m u ps qs} (h : Traversal τ scoreAt b m u ps)
    (g : Traversal τ scoreAt b m u qs) (e : ps.map Piece.delta = qs.map Piece.delta) :
    ps = qs := by
  induction h generalizing qs with
  | done => cases g <;> simp_all
  | @cons b m u d ps hm tail ih =>
    cases g with
    | done => simp at hm
    | @cons _ _ _ d' qs _ t =>
      simp only [List.map_cons,List.cons.injEq] at e
      have eq : d = d' := e.1
      subst d'
      rw [ih t e.2]

theorem Traversal.lengths {b m u ps} (h : Traversal τ scoreAt b m u ps) :
    (ps.map Piece.len).sum = m := by
  induction h with
  | done => rfl
  | @cons b m u d ps hm tail ih =>
    rw [List.map_cons,List.sum_cons,ih]
    exact Nat.add_sub_of_le (first_hit τ (fun i => scoreAt u (b+i)) m).1.1

lemma Traversal.pos {b m u p ps} (h : Traversal τ scoreAt b m u (p::ps)) : 0 < m := by
  cases h with
  | cons hm _ => exact hm

theorem Traversal.inactive_tail {b m u ps} (h : Traversal τ scoreAt b m u ps) :
    ∀ p ∈ ps.dropLast, Piece.active τ scoreAt p := by
  induction h with
  | done => simp
  | @cons b m u d ps hm tail ih =>
    cases ps with
    | nil => simp
    | cons x xs =>
      have lt : (nextPiece τ scoreAt b m u d).len < m := by
        exact Nat.sub_pos_iff_lt.mp tail.pos
      have act : Piece.active τ scoreAt (nextPiece τ scoreAt b m u d) :=
        (first_hit τ (fun i => scoreAt u (b+i)) m).1.2.resolve_right lt.ne
      simp only [List.dropLast_cons_cons,List.mem_cons,forall_eq_or_imp]
      exact ⟨act,ih⟩

#print axioms Traversal.replay
#print axioms Traversal.lengths
#print axioms Traversal.inactive_tail
end
end LongRunVariance.Symbol
