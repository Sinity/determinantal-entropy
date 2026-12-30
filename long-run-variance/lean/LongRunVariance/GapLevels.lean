import LongRunVariance.Neighbors

namespace LongRunVariance.Symbol
noncomputable section
open Finset
variable {n : ℕ} {J : Mask n}

lemma Gap.bounds (g : Gap J) : g.a ≤ g.newSlot ∧ g.newSlot ≤ g.b := by
  unfold newSlot
  split <;> simp [g.lt.le]

lemma Gap.kept (g : Gap J) (r : Levels J) (z : ℤ) (s : Fin (n+1) → ℤ)
    (i : Fin (n+1)) (hi : i ∈ jumps J) (ne : i ≠ g.a) :
    plateau (g.image r z).1.val s (g.image r z).2 i = plateau J s r i := by
  have p := (g.mem r z i).mpr (Or.inl hi)
  have e : later (g.image r z).1.val i ↔ later J i := by
    constructor
    · rintro ⟨k,hk,h⟩
      rcases (g.mem r z k).mp hk with a|rfl
      · exact ⟨k,a,h⟩
      rcases g.side with ⟨a,b⟩|⟨a,b⟩
      · exact ⟨g.b,b,h.trans_le g.bounds.2⟩
      have u : i < g.a := lt_of_le_of_ne (le_of_not_gt (fun l => b ⟨i,hi,l⟩)) ne
      exact ⟨g.a,a,u⟩
    · rintro ⟨k,hk,h⟩
      exact ⟨k,(g.mem r z k).mpr (Or.inl hk),h⟩
  rw [plateau_jump _ _ _ p,plateau_jump _ _ _ hi]
  by_cases q : later J i
  · have u := And.intro p (e.mpr q)
    rw [levelAt,levelAt,dif_pos u,dif_pos (And.intro hi q)]
    exact congrArg (fun x => doubled x i) ((insert_preserves (⟨J,r⟩ : Source n)
      {g.newSlot} (singleton_nonempty _) (fun _ => z)).2 ⟨i,hi,q⟩ u)
  · simp [levelAt,e,q]

lemma Gap.inside (g : Gap J) (r : Levels J) (z : ℤ) (s : Fin (n+1) → ℤ)
    (i : Fin (n+1)) (l : g.a ≤ i) (u : i < g.b) :
    plateau (g.image r z).1.val s (g.image r z).2 i = doubled z g.a ∧
    plateau J s r i = plateau J s r g.a := by
  have q (k) (hk : k ∈ jumps J) (p : k ≤ i) : k ≤ g.a :=
    le_of_not_gt fun h => u.not_ge ((g.clear k hk h).trans p)
  refine ⟨?_,plateau_same l q s r⟩
  have a : g.a ∈ jumps (g.image r z).1.val := (g.mem r z _).mpr g.left
  have b : g.b ∈ jumps (g.image r z).1.val := (g.mem r z _).mpr g.right
  have m (k) (hk : k ∈ jumps (g.image r z).1.val) (p : k ≤ i) : k ≤ g.a := by
    rcases (g.mem r z _).mp hk with t|rfl
    · exact q k t p
    unfold newSlot at p ⊢
    by_cases t : g.a ∈ jumps J
    · rw [if_pos t] at p; exact (u.not_ge p).elim
    · rw [if_neg t]
  rw [plateau_same l m s (g.image r z).2]
  exact inserted_level (⟨J,r⟩ : Source n) {g.newSlot} (singleton_nonempty _) (fun _ => z)
    s g.a a (g.side.imp And.left And.right) ⟨g.b,b,g.lt⟩

#print axioms Gap.inside
end
end LongRunVariance.Symbol
