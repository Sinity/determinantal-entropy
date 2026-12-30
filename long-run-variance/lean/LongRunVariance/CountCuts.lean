import LongRunVariance.Replay

namespace LongRunVariance.Symbol
noncomputable section
open Classical

def activeCount (τ : ℝ) (a : ℤ → ℕ → ℝ) (ps : List Piece) :=
  (ps.filter fun p => decide (Piece.active τ a p)).length

variable {τ : ℝ} {a : ℤ → ℕ → ℝ} {b m : ℕ} {u : ℤ} {ps : List Piece}

lemma Traversal.one_tail (h : Traversal τ a b m u ps) :
    ps.length ≤ activeCount τ a ps + 1 := by
  have g := h.inactive_tail
  clear h
  induction ps with
  | nil => simp
  | cons p ps ih =>
    cases ps with
    | nil => simp
    | cons q qs =>
      rw [List.dropLast_cons_cons] at g
      have hp := g p (by simp)
      have s := ih (fun i hi => g i (by simp [hi]))
      simpa [activeCount,hp] using Nat.succ_le_succ s

def BadRun (τ : ℝ) (a : ℤ → ℕ → ℝ) (b m : ℕ) (u : ℤ) :=
  ∃ r ≤ m, τ ≤ |running (fun i => a u (b+i)) r|

theorem Traversal.count (h : Traversal τ a b m u ps) (ht : 0 < τ)
    (bad : BadRun τ a b m u) :
    1 ≤ activeCount τ a ps ∧ ps.length ≤ 2*activeCount τ a ps := by
  have le := h.one_tail
  suffices 1 ≤ activeCount τ a ps from ⟨this,by omega⟩
  cases h with
  | done =>
    obtain ⟨r,h,e⟩ := bad
    have q : r = 0 := by omega
    simp [q,running,ht.not_ge] at e
  | @cons b m u d ps hm _ =>
    have g : Piece.active τ a (nextPiece τ a b m u d) := cut_active bad
    simp [activeCount,g]

#print axioms Traversal.count
end
end LongRunVariance.Symbol
