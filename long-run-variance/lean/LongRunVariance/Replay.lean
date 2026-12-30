import LongRunVariance.Pieces

namespace LongRunVariance.Symbol
noncomputable section

variable {τ : ℝ} {a : ℤ → ℕ → ℝ}

theorem Traversal.consume {b m u ps qs} (h : Traversal τ a b m u ps)
    (g : Traversal τ a b m u qs) {ds es : List ℤ}
    (e : ps.map Piece.delta ++ ds = qs.map Piece.delta ++ es) : ps = qs ∧ ds = es := by
  induction h generalizing qs with
  | done => cases g <;> simp_all
  | @cons b m u d ps hm tail ih =>
    cases g with
    | done => simp at hm
    | @cons _ _ _ d' qs _ t =>
      simp only [List.map_cons,List.cons_append,List.cons.injEq] at e
      have eq : d = d' := e.1
      subst d'
      obtain ⟨rfl,rfl⟩ := ih t e.2
      exact ⟨rfl,rfl⟩

structure Run where
  start : ℕ
  len : ℕ
  level : ℤ
  scores : ℤ → ℕ → ℝ

def Run.valid (τ : ℝ) (r : Run) (ps : List Piece) :=
  Traversal τ r.scores r.start r.len r.level ps

def displacements (ps : List (List Piece)) := ps.flatten.map Piece.delta

/-- All runs use one padded displacement list. The original source fixes
the run order, the score functions, and which runs are to be cut. Each
cut reads exactly its own prefix, even when different runs have equal data. -/
theorem replay_runs {runs : List Run} {xs ys : List (List Piece)}
    (hx : List.Forall₂ (Run.valid τ) runs xs) (hy : List.Forall₂ (Run.valid τ) runs ys)
    (e : displacements xs = displacements ys) : xs = ys := by
  induction hx generalizing ys with
  | nil => cases hy; rfl
  | cons h hs ih =>
    cases hy with
    | cons g gs =>
      simp only [displacements,List.flatten_cons,List.map_append] at e
      obtain ⟨a,b⟩ := Traversal.consume h g e
      rw [a,ih gs b]

#print axioms replay_runs
end
end LongRunVariance.Symbol
