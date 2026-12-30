import LongRunVariance.MarkHeight

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset
variable {n : ℕ} {R N L T : ℝ} {J : Mask n} {s : Fin (n+1) → ℤ} {r : Levels J}

lemma unmarked_front (hr : 0 < R) (T : ℝ) (p : Grouping R N L s r)
    (ne : (marks T p).Nonempty) (j : JumpSlot J) (e : (p j).1.pieces = [])
    (i : Fin (frontSlots J j.val).card) :
    atHeight s (marked T p ne) (forward j i).val = (beforeLevel J s r j.val:ℝ)/2 := by
  let y := marked T p ne
  have pres : Preserves ⟨J,r⟩ y := insert_preserves _ _ ne _
  have g : ∀ k ∈ jumps y.1.val, k < j.val → k.val < frontBase j := by
    intro k hk h
    by_contra! a
    have size := front_size j
    let l : Fin (frontSlots J j.val).card := ⟨0,by unfold frontBase at a; omega⟩
    have b := front_rank j l
    have c : l.val = 0 := rfl
    have d : (forward j l).val ≤ k := by unfold frontBase at a; omega
    have m : k ∈ frontSlots J j.val :=
      mem_front.mpr ⟨h,fun u hu t => ((mem_front.mp (forward j l).property).2 u hu t).trans_le d⟩
    obtain ⟨q,hq,_⟩ := inside_front hr T p j m hk
    simp [e] at hq
  have size := front_size j
  let k : Fin (n+1) := ⟨frontBase j,by unfold frontBase; omega⟩
  have h := front_rank j i
  have a : k ≤ (forward j i).val := by change frontBase j ≤ _; unfold frontBase; omega
  have b : (jumps y.1.val).filter (· ≤ (forward j i).val) =
      (jumps y.1.val).filter (· < k) := by
    ext l
    simp only [mem_filter]
    exact ⟨fun q => ⟨q.1,g l q.1 (q.2.trans_lt (mem_front.mp (forward j i).property).1)⟩,
      fun q => ⟨q.1,q.2.le.trans a⟩⟩
  have u := before_anchor s y pres j k (by change frontBase j + _ = _; unfold frontBase; omega)
  change (plateau y.1.val s y.2 (forward j i).val:ℝ)/2 = _
  rw [← u]
  simp only [plateau,beforeLevel,b]

lemma unmarked_back (hr : 0 < R) (T : ℝ) (p : Grouping R N L s r)
    (ne : (marks T p).Nonempty) (j : JumpSlot J) (e : (p j).2.pieces = [])
    (i : Fin (backSlots J j.val).card) :
    atHeight s (marked T p ne) (prevSlot (reverseOrder j i).val) =
      (plateau J s r j.val:ℝ)/2 := by
  let y := marked T p ne
  obtain ⟨a,b⟩ := mem_back.mp (reverseOrder j i).property
  have l : ¬ later y.1.val j.val := by
    rintro ⟨k,hk,h⟩
    rcases inside_back hr T p j (mem_back.mpr ⟨h,b⟩) hk with ⟨_,u⟩|⟨q,hq,_⟩
    · exact u e
    · simp [e] at hq
  have g : j.val ∈ jumps y.1.val := (mem_extended T p _).mpr (.inl j.property)
  change (plateau y.1.val s y.2 (prevSlot (reverseOrder j i).val):ℝ)/2 = _
  rw [back_plateau s y.2 (mem_back.mpr ⟨a,l⟩),plateau_jump _ _ _ g,plateau_jump _ _ _ j.property]
  simp [levelAt,l,b]

#print axioms unmarked_front
#print axioms unmarked_back
end
end LongRunVariance.Symbol.Propagation
