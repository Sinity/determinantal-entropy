import LongRunVariance.Records

noncomputable section
namespace LongRunVariance.Symbol
open Finset
variable {n : ℕ}

abbrev NonemptyMask (n : ℕ) := {J : Mask n // (jumps J).Nonempty}
abbrev Label (n : ℕ) := Σ J : NonemptyMask n, Levels J.val

/-- Twice the physical height, including the half step per arrival. -/
def doubled (x : ℤ) (i : Fin (n+1)) : ℤ := 2*x + i.val + 1

def levelAt (J : Mask n) (s : Fin (n+1) → ℤ) (r : Levels J) (i : Fin (n+1)) : ℤ := by
  classical
  exact if h : i ∈ jumps J ∧ later J i then doubled (r ⟨i,h⟩) i
    else doubled (s (Fin.last n)) (Fin.last n)

def plateau (J : Mask n) (s : Fin (n+1) → ℤ) (r : Levels J) (i : Fin (n+1)) : ℤ :=
  let S := (jumps J).filter (· ≤ i)
  if h : S.Nonempty then levelAt J s r (S.max' h) else 0

def beforeLevel (J : Mask n) (s : Fin (n+1) → ℤ) (r : Levels J) (i : Fin (n+1)) : ℤ :=
  let S := (jumps J).filter (· < i)
  if h : S.Nonempty then levelAt J s r (S.max' h) else 0

def rise (J : Mask n) (s : Fin (n+1) → ℤ) (r : Levels J) (i : Fin (n+1)) :=
  plateau J s r i - beforeLevel J s r i

lemma plateau_jump (J : Mask n) (s : Fin (n+1) → ℤ) (r : Levels J)
    {i : Fin (n+1)} (hi : i ∈ jumps J) : plateau J s r i = levelAt J s r i := by
  let S := (jumps J).filter (· ≤ i)
  have m : i ∈ S := mem_filter.mpr ⟨hi,le_rfl⟩
  have h : S.Nonempty := ⟨i,m⟩
  have e : S.max' h = i := le_antisymm (mem_filter.mp (max'_mem S h)).2 (le_max' _ _ m)
  unfold plateau; dsimp only
  rw [dif_pos h,e]

lemma rise_free (J : Mask n) (s : Fin (n+1) → ℤ) (r : Levels J)
    {i : Fin (n+1)} (hi : i ∉ jumps J) : rise J s r i = 0 := by
  have e : (jumps J).filter (· ≤ i) = (jumps J).filter (· < i) := by
    ext j
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1,lt_of_le_of_ne h.2 (by rintro rfl; exact hi h.1)⟩,
      fun h => ⟨h.1,h.2.le⟩⟩
  simp only [rise,plateau,beforeLevel,e,sub_self]

theorem rise_injective (J : Mask n) (s : Fin (n+1) → ℤ) :
    Function.Injective (rise J s) := by
  intro r t h
  have eq (i : Fin (n+1)) (hi : i ∈ jumps J) : levelAt J s r i = levelAt J s t i := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have q := congrFun h i
      have pre : beforeLevel J s r i = beforeLevel J s t i := by
        unfold beforeLevel
        dsimp only
        split
        · rename_i hn
          have a := mem_filter.mp (max'_mem _ hn)
          exact ih _ a.2 a.1
        · rfl
      rw [rise,rise,plateau_jump J s r hi,plateau_jump J s t hi,pre] at q
      omega
  funext i
  have e := eq i.val i.property.1
  rw [levelAt,levelAt,dif_pos i.property,dif_pos i.property] at e
  change doubled (r i) i.val = doubled (t i) i.val at e
  unfold doubled at e
  omega

#print axioms rise_injective
end LongRunVariance.Symbol
