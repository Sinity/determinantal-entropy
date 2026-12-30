import LongRunVariance.Image
import LongRunVariance.ArrivalSlots

namespace LongRunVariance.Symbol
noncomputable section
open Finset
variable {n : ℕ} {J : Mask n}

structure Gap (J : Mask n) where
  a : Fin (n+1)
  b : Fin (n+1)
  lt : a < b
  clear : ∀ i ∈ jumps J, a < i → b ≤ i
  side : (a ∉ jumps J ∧ b ∈ jumps J) ∨ (a ∈ jumps J ∧ ¬ later J a)

def Gap.newSlot (g : Gap J) := if g.a ∈ jumps J then g.b else g.a

lemma Gap.free (g : Gap J) : g.newSlot ∉ jumps J := by
  unfold newSlot
  rcases g.side with ⟨p,_⟩|⟨p,q⟩
  · rwa [if_neg p]
  · rw [if_pos p]
    exact fun h => q ⟨g.b,h,g.lt⟩

lemma Gap.left (g : Gap J) : g.a ∈ jumps J ∨ g.a = g.newSlot := by
  by_cases a : g.a ∈ jumps J
  · exact Or.inl a
  · exact Or.inr (by simp [newSlot,a])

lemma Gap.right (g : Gap J) : g.b ∈ jumps J ∨ g.b = g.newSlot := by
  rcases g.side with ⟨_,q⟩|⟨p,_⟩
  · exact Or.inl q
  · exact Or.inr (by simp [newSlot,p])

def Gap.image (g : Gap J) (r : Levels J) (z : ℤ) :=
  insertImage ⟨J,r⟩ {g.newSlot} (singleton_nonempty _) (fun _ => z)

lemma Gap.mem (g : Gap J) (r : Levels J) (z : ℤ) (i : Fin (n+1)) :
    i ∈ jumps (g.image r z).1.val ↔ i ∈ jumps J ∨ i = g.newSlot := by
  exact (mem_extend ⟨J,r⟩ {g.newSlot} i).trans (by simp)

lemma before_prev (J : Mask n) (s : Fin (n+1) → ℤ) (r : Levels J)
    (i : Fin (n+1)) (h : 0 < i.val) : beforeLevel J s r i = plateau J s r (prevSlot i) := by
  have e : (jumps J).filter (· < i) = (jumps J).filter (· ≤ prevSlot i) := by
    ext k
    simp only [mem_filter,prevSlot,Fin.lt_def,Fin.le_def]
    exact and_congr_right fun _ => by omega
  simp only [beforeLevel,plateau,e]

lemma plateau_same {i j : Fin (n+1)} (a : i ≤ j) (h : ∀ k ∈ jumps J, k ≤ j → k ≤ i)
    (s : Fin (n+1) → ℤ) (r : Levels J) : plateau J s r j = plateau J s r i := by
  have e : (jumps J).filter (· ≤ j) = (jumps J).filter (· ≤ i) := by
    ext k
    simp only [mem_filter]
    exact ⟨fun p => ⟨p.1,h k p.1 p.2⟩,fun p => ⟨p.1,p.2.trans a⟩⟩
  simp only [plateau,e]

#print axioms Gap.free
end
end LongRunVariance.Symbol
