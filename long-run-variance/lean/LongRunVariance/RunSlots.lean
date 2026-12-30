import LongRunVariance.Plateau

namespace LongRunVariance.Symbol
noncomputable section
open Finset
variable {n : ℕ}

abbrev JumpSlot (J : Mask n) := ↥(jumps J)
abbrev FreeSlot (J : Mask n) := {i // i ∉ jumps J}

def frontSlots (J : Mask n) (j : Fin (n+1)) :=
  (Iio j).filter (fun i => ∀ k ∈ jumps J, k < j → k < i)

def backSlots (J : Mask n) (j : Fin (n+1)) :=
  if (jumps J).filter (j < ·) = ∅ then Ioi j else ∅

lemma mem_front {J : Mask n} {i j : Fin (n+1)} :
    i ∈ frontSlots J j ↔ i < j ∧ ∀ k ∈ jumps J, k < j → k < i := by
  simp only [frontSlots,mem_filter,mem_Iio]

lemma mem_back {J : Mask n} {i j : Fin (n+1)} :
    i ∈ backSlots J j ↔ j < i ∧ ¬ later J j := by
  have e : (jumps J).filter (j < ·) = ∅ ↔ ¬ later J j := by
    simp [later,Finset.ext_iff]
  unfold backSlots
  split
  · rename_i h; simp [e.mp h]
  · rename_i h; simp [not_not.mp (mt e.mpr h)]

lemma front_free {J : Mask n} {i j : Fin (n+1)} (h : i ∈ frontSlots J j) :
    i ∉ jumps J := fun q => (lt_irrefl i) ((mem_front.mp h).2 i q (mem_front.mp h).1)

lemma back_free {J : Mask n} {i j : Fin (n+1)} (h : i ∈ backSlots J j) :
    i ∉ jumps J := fun q => (mem_back.mp h).2 ⟨i,q,(mem_back.mp h).1⟩

lemma front_unique {J : Mask n} {i j k : Fin (n+1)} (hj : j ∈ jumps J) (hk : k ∈ jumps J)
    (a : i ∈ frontSlots J j) (b : i ∈ frontSlots J k) : j = k := by
  obtain ⟨p,q⟩ := mem_front.mp a
  obtain ⟨r,s⟩ := mem_front.mp b
  exact le_antisymm (le_of_not_gt (fun h => r.not_ge (q k hk h).le))
    (le_of_not_gt (fun h => p.not_ge (s j hj h).le))

lemma front_back {J : Mask n} {i j k : Fin (n+1)} (hj : j ∈ jumps J)
    (a : i ∈ frontSlots J j) (b : i ∈ backSlots J k) : False :=
  (mem_back.mp b).2 ⟨j,hj,lt_trans (mem_back.mp b).1 (mem_front.mp a).1⟩

theorem slot_cover {J : Mask n} (hn : (jumps J).Nonempty) (i : FreeSlot J) :
    ∃ j : JumpSlot J, i.val ∈ frontSlots J j.val ∨ i.val ∈ backSlots J j.val := by
  let S := (jumps J).filter (i.val < ·)
  by_cases h : S.Nonempty
  · let j := S.min' h
    obtain ⟨hj,lt⟩ := mem_filter.mp (min'_mem S h)
    refine ⟨⟨j,hj⟩,Or.inl (mem_front.mpr ⟨lt,?_⟩)⟩
    intro k hk g
    by_contra! p
    have ne : i.val ≠ k := fun e => i.property (e.symm ▸ hk)
    exact g.not_ge (min'_le S k (mem_filter.mpr ⟨hk,lt_of_le_of_ne p ne⟩))
  · let j := (jumps J).max' hn
    have hj : j ∈ jumps J := max'_mem _ _
    have a : j < i.val := by
      have ne : j ≠ i.val := fun e => i.property (e ▸ hj)
      exact lt_of_le_of_ne (le_of_not_gt (fun g => h ⟨j,mem_filter.mpr ⟨hj,g⟩⟩)) ne
    refine ⟨⟨j,hj⟩,Or.inr (mem_back.mpr ⟨a,?_⟩)⟩
    rintro ⟨k,hk,p⟩
    exact p.not_ge (le_max' _ _ hk)

#print axioms slot_cover
end
end LongRunVariance.Symbol
