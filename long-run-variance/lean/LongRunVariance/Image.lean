import LongRunVariance.Insertions

namespace LongRunVariance.Symbol
noncomputable section
open Finset
variable {n : ℕ}

def extendMask (x : Source n) (I : Finset (Fin (n+1))) : Mask n :=
  fun i => x.1 i || decide (i ∈ I)

lemma mem_extend (x : Source n) (I : Finset (Fin (n+1))) (i : Fin (n+1)) :
    i ∈ jumps (extendMask x I) ↔ i ∈ jumps x.1 ∨ i ∈ I := by
  simp [extendMask,jumps]

def insertImage (x : Source n) (I : Finset (Fin (n+1))) (hi : I.Nonempty)
    (level : Fin (n+1) → ℤ) : Label n := by
  classical
  have ne : (jumps (extendMask x I)).Nonempty := by
    obtain ⟨i,h⟩ := hi
    exact ⟨i,(mem_extend x I i).mpr (.inr h)⟩
  exact ⟨⟨extendMask x I,ne⟩,fun i =>
    if h : i.val ∈ jumps x.1 ∧ later x.1 i.val then x.2 ⟨i.val,h⟩ else level i.val⟩

lemma insert_preserves (x : Source n) (I : Finset (Fin (n+1))) (hi : I.Nonempty)
    (level : Fin (n+1) → ℤ) : Preserves x (insertImage x I hi level) := by
  constructor
  · intro i hx
    simp [insertImage,extendMask,hx]
  · intro i h
    simp only [insertImage,dif_pos i.property]

lemma insert_count (x : Source n) (I : Finset (Fin (n+1))) (hi : I.Nonempty)
    (level : Fin (n+1) → ℤ) :
    (inserted x (insertImage x I hi level)).card ≤ I.card := by
  apply card_le_card
  intro i h
  have g := mem_sdiff.mp h
  exact ((mem_extend x I i).mp g.1).resolve_left g.2

lemma inserted_level (x : Source n) (I : Finset (Fin (n+1))) (hi : I.Nonempty)
    (level : Fin (n+1) → ℤ) (s : Fin (n+1) → ℤ) (i : Fin (n+1))
    (a : i ∈ jumps (extendMask x I)) (new : i ∉ jumps x.1 ∨ ¬ later x.1 i)
    (more : later (extendMask x I) i) :
    plateau (insertImage x I hi level).1.val s (insertImage x I hi level).2 i =
      doubled (level i) i := by
  have b : ¬ (i ∈ jumps x.1 ∧ later x.1 i) := fun g => new.elim (· g.1) (· g.2)
  change plateau (extendMask x I) s (insertImage x I hi level).2 i = _
  refine (plateau_jump (extendMask x I) s (insertImage x I hi level).2 a).trans ?_
  simp only [levelAt,insertImage,dif_pos (And.intro a more),dif_neg b]

#print axioms insert_preserves
#print axioms insert_count
#print axioms inserted_level
end
end LongRunVariance.Symbol
