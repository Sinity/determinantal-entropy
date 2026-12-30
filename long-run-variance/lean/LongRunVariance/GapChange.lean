import LongRunVariance.GapOutside
import LongRunVariance.CompareJumps

namespace LongRunVariance.Symbol
noncomputable section
open Finset
variable {n : ℕ} {J : Mask n}

def Gap.shift (g : Gap J) (r : Levels J) (z : ℤ) (s : Fin (n+1) → ℤ) :=
  doubled z g.a - plateau J s r g.a

lemma Gap.level_change (g : Gap J) (r : Levels J) (z : ℤ) (s : Fin (n+1) → ℤ)
    (i : Fin (n+1)) :
    plateau (g.image r z).1.val s (g.image r z).2 i - plateau J s r i =
      if g.a ≤ i ∧ i < g.b then g.shift r z s else 0 := by
  split
  · rename_i h
    obtain ⟨p,q⟩ := g.inside r z s i h.1 h.2
    rw [p,q]; rfl
  · rename_i h
    rw [g.outside r z s i (by omega),sub_self]

lemma Gap.before_change (g : Gap J) (r : Levels J) (z : ℤ) (s : Fin (n+1) → ℤ)
    (i : Fin (n+1)) :
    beforeLevel (g.image r z).1.val s (g.image r z).2 i - beforeLevel J s r i =
      if g.a < i ∧ i ≤ g.b then g.shift r z s else 0 := by
  by_cases h : 0 < i.val
  · rw [before_prev _ _ _ i h,before_prev _ _ _ i h,g.level_change]
    have e : g.a ≤ prevSlot i ∧ prevSlot i < g.b ↔ g.a < i ∧ i ≤ g.b := by
      simp only [prevSlot,Fin.le_def,Fin.lt_def]
      omega
    simp only [e]
  · have e (K : Mask n) : (jumps K).filter (· < i) = ∅ := by
      ext k
      simp [show ¬ k < i by omega]
    simp [beforeLevel,e,show ¬ g.a < i by omega]

lemma Gap.rise_change (g : Gap J) (r : Levels J) (z : ℤ) (s : Fin (n+1) → ℤ)
    (i : Fin (n+1)) :
    rise (g.image r z).1.val s (g.image r z).2 i - rise J s r i =
      (if i = g.a then g.shift r z s else 0) - (if i = g.b then g.shift r z s else 0) := by
  have a := g.level_change r z s i
  have b := g.before_change r z s i
  have l := g.lt
  unfold rise
  split_ifs at * <;> omega

#print axioms Gap.rise_change
end
end LongRunVariance.Symbol
