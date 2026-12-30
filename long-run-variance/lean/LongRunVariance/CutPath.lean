import LongRunVariance.Replay

namespace LongRunVariance.Symbol
noncomputable section
variable {τ : ℝ} {a : ℤ → ℕ → ℝ}

def follows (x : ℕ → ℤ) (p : Piece) : Prop :=
  p.level = x p.start ∧ p.delta = x (p.start+p.len) - x p.start

theorem cut_path (ht : 0 < τ) (a : ℤ → ℕ → ℝ) (x : ℕ → ℤ) (b m : ℕ) :
    ∃ ps, Traversal τ a b m (x b) ps ∧ (∀ p ∈ ps, follows x p) ∧
      (ps.map Piece.delta).sum = x (b+m) - x b := by
  induction m using Nat.strong_induction_on generalizing b with
  | ind m ih =>
    by_cases h : m = 0
    · subst m
      exact ⟨[],.done _ _,by simp,by simp⟩
    have hm : 0 < m := Nat.pos_of_ne_zero h
    let l := cutLength τ (fun i => a (x b) (b+i)) m
    have hl : 0 < l := cut_positive ht _ hm
    have le : l ≤ m := (first_hit τ (fun i => a (x b) (b+i)) m).1.1
    let d := x (b+l) - x b
    obtain ⟨ps,g,u,e⟩ := ih (m-l) (by omega) (b+l)
    have he : x b + d = x (b+l) := by unfold d; omega
    refine ⟨nextPiece τ a b m (x b) d :: ps,.cons hm ?_,?_,?_⟩
    · rw [he]
      exact g
    · intro p hp
      rcases List.mem_cons.mp hp with rfl|hp
      · exact ⟨rfl,rfl⟩
      · exact u p hp
    · rw [List.map_cons,List.sum_cons,e,show b+l+(m-l) = b+m by omega]
      change d + _ = _
      unfold d
      omega

theorem Traversal.path_unique {x : ℕ → ℤ} {b m u ps qs}
    (h : Traversal τ a b m u ps) (g : Traversal τ a b m u qs)
    (p : ∀ i ∈ ps, follows x i) (q : ∀ i ∈ qs, follows x i) : ps = qs := by
  induction h generalizing qs with
  | done => cases g <;> simp_all
  | @cons b m u d ps hm tail ih =>
    cases g with
    | done => simp at hm
    | @cons _ _ _ d' qs _ t =>
      have e : d = d' := (p (nextPiece τ a b m u d) (by simp)).2.trans
        (q (nextPiece τ a b m u d') (by simp)).2.symm
      subst d'
      have s := ih t (fun i hi => p i (by simp [hi]))
        (fun i hi => q i (by simp [hi]))
      rw [s]

#print axioms cut_path
#print axioms Traversal.path_unique
end
end LongRunVariance.Symbol
