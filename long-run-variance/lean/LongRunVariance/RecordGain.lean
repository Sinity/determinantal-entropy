import LongRunVariance.SlotPlace

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset
variable {n : ℕ} {R N L T : ℝ} {J : Mask n} {s : Fin (n+1) → ℤ} {r : Levels J}

lemma keep_jump (y : Label n) (pres : Preserves ⟨J,r⟩ y) {i : Fin (n+1)}
    (hi : i ∈ jumps J) : i ∈ jumps y.1.val :=
  mem_filter.mpr ⟨mem_univ _,pres.1 i (mem_filter.mp hi).2⟩

lemma keep_height (s : Fin (n+1) → ℤ) (y : Label n) (pres : Preserves ⟨J,r⟩ y)
    (i : Fin (n+1)) (hi : i ∈ jumps J) (late : later J i) :
    plateau y.1.val s y.2 i = plateau J s r i := by
  have g := keep_jump y pres hi
  have a : later y.1.val i := by
    obtain ⟨k,hk,h⟩ := late
    exact ⟨k,keep_jump y pres hk,h⟩
  rw [plateau_jump _ _ _ g,plateau_jump _ _ _ hi,levelAt,levelAt,
    dif_pos ⟨g,a⟩,dif_pos ⟨hi,late⟩]
  exact congrArg (fun z => doubled z i) (pres.2 ⟨i,hi,late⟩ ⟨g,a⟩)

lemma old_cost (N L : ℝ) (s : Fin (n+1) → ℤ) (h : (jumps J).Nonempty)
    (r : Levels J) (j : JumpSlot J) :
    arrivals J (updatedLog N L s ⟨⟨J,h⟩,r⟩) j = sideCost N L s r j := by
  simp only [arrivals,updatedLog,atHeight,sideCost,sideLog,leftData,rightData]
  exact congrArg₂ (· + ·)
    (sum_congr rfl fun i _ => by rw [front_plateau s r (forward j i).property])
    (sum_congr rfl fun i _ => by rw [back_plateau s r (reverseOrder j i).property])

lemma gain_identity (N L : ℝ) (s : Fin (n+1) → ℤ) (h : (jumps J).Nonempty)
    (y : Label n) (pres : Preserves ⟨J,r⟩ y) :
    Symbol.likelihood N L s y - Symbol.likelihood N L s ⟨⟨J,h⟩,r⟩ =
      (∑ j, arrivals J (updatedLog N L s y) j) - ∑ j, sideCost N L s r j := by
  let f := updatedLog N L s y
  let g := updatedLog N L s ⟨⟨J,h⟩,r⟩
  have e := arrival_sum h (fun i => f i - g i) (fun i a b => by
    simp only [f,g,updatedLog,atHeight,keep_height s y pres i a b,sub_self])
  simp_rw [← old_cost N L s h r]
  simp only [sum_sub_distrib] at e
  change (∑ i : Fin n, f i.castSucc) - (∑ i : Fin n, g i.castSucc) = _
  rw [e,← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by unfold arrivals f g; ring

#print axioms gain_identity
end
end LongRunVariance.Symbol.Propagation
