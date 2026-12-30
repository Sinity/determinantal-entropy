import LongRunVariance.GapLevels

namespace LongRunVariance.Symbol
noncomputable section
open Finset
variable {n : ℕ} {J : Mask n}

lemma Gap.at_right (g : Gap J) (r : Levels J) (z : ℤ) (s : Fin (n+1) → ℤ) :
    plateau (g.image r z).1.val s (g.image r z).2 g.b = plateau J s r g.b := by
  rcases g.side with ⟨_,b⟩|⟨a,p⟩
  · exact g.kept r z s _ b g.lt.ne'
  have e : ¬ later (g.image r z).1.val g.b := by
    rintro ⟨k,hk,h⟩
    rcases (g.mem r z _).mp hk with q|rfl
    · exact p ⟨k,q,g.lt.trans h⟩
    · exact h.not_ge g.bounds.2
  have v : g.b ∈ jumps (g.image r z).1.val := (g.mem r z _).mpr g.right
  rw [plateau_jump _ _ _ v,plateau_same g.lt.le
    (fun k hk _ => le_of_not_gt fun h => p ⟨k,hk,h⟩) s r,plateau_jump _ _ _ a]
  simp [levelAt,p,e]

theorem Gap.outside (g : Gap J) (r : Levels J) (z : ℤ) (s : Fin (n+1) → ℤ)
    (i : Fin (n+1)) (h : i < g.a ∨ g.b ≤ i) :
    plateau (g.image r z).1.val s (g.image r z).2 i = plateau J s r i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases b : i = g.b
    · subst i; exact g.at_right r z s
    by_cases hj : i ∈ jumps J
    · exact g.kept r z s i hj (by have := g.lt; omega)
    have ne : i ≠ g.newSlot := by
      have := g.bounds
      omega
    have q := mt (g.mem r z i).mp (not_or.mpr ⟨hj,ne⟩)
    have a := sub_eq_zero.mp (rise_free J s r hj)
    have c := sub_eq_zero.mp (rise_free _ s (g.image r z).2 q)
    rw [a,c]
    by_cases p : 0 < i.val
    · rw [before_prev _ _ _ i p,before_prev _ _ _ i p]
      apply ih (prevSlot i)
      · simp only [prevSlot,Fin.lt_def]; omega
      · simp only [prevSlot,Fin.lt_def,Fin.le_def]; omega
    · have e (K : Mask n) : (jumps K).filter (· < i) = ∅ := by
        ext k
        simp [show ¬ k < i by omega]
      simp [beforeLevel,e]

#print axioms Gap.outside
end
end LongRunVariance.Symbol
