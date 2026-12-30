import LongRunVariance.GapGain
import LongRunVariance.SlotData

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset
variable {n : ℕ} {J : Mask n}

def frontGap (j : JumpSlot J) (i : Fin (frontSlots J j.val).card) : Gap J :=
  ⟨(forward j i).val,j.val,(mem_front.mp (forward j i).property).1,
    fun k hk a => le_of_not_gt fun p => a.not_ge ((mem_front.mp (forward j i).property).2 k hk p).le,
    Or.inl ⟨front_free (forward j i).property,j.property⟩⟩

def backGap (j : JumpSlot J) (i : Fin (backSlots J j.val).card) : Gap J :=
  ⟨j.val,(reverseOrder j i).val,(mem_back.mp (reverseOrder j i).property).1,
    fun k hk a => ((mem_back.mp (reverseOrder j i).property).2 ⟨k,hk,a⟩).elim,
    Or.inr ⟨j.property,(mem_back.mp (reverseOrder j i).property).2⟩⟩

lemma front_score (s : Fin (n+1) → ℤ) (r : Levels J) (N L : ℝ)
    (j : JumpSlot J) (i : Fin (frontSlots J j.val).card) :
    (frontGap j i).score r s N L = tilt (scores N L (leftStart s r j) (leftData s j)) i := by
  have b : (frontGap j i).base r s = leftStart s r j := by
    simp only [Gap.base,frontGap,leftStart,front_plateau s r (forward j i).property]
  rw [Gap.score,b,tilt]
  symm
  apply sum_bij (fun k _ => (forward j k).val)
  · intro k hk
    exact mem_Ico.mpr ⟨(forward j).monotone (mem_Ici.mp hk),(mem_front.mp (forward j k).property).1⟩
  · intro k _ l _ p
    exact (forward j).injective (Subtype.ext p)
  · intro l hl
    obtain ⟨a,p⟩ := mem_Ico.mp hl
    have m : l ∈ frontSlots J j.val := mem_front.mpr
      ⟨p,fun k hk g => ((mem_front.mp (forward j i).property).2 k hk g).trans_le a⟩
    obtain ⟨k,hk⟩ := (forward j).surjective ⟨l,m⟩
    refine ⟨k,mem_Ici.mpr ((forward j).le_iff_le.mp ?_),congrArg Subtype.val hk⟩
    rw [hk]
    exact a
  · intros; rfl

lemma back_score (s : Fin (n+1) → ℤ) (r : Levels J) (N L : ℝ)
    (j : JumpSlot J) (i : Fin (backSlots J j.val).card) :
    (backGap j i).score r s N L = tilt (scores N L (rightStart s r j) (rightData s j)) i := by
  have e (k l) : (reverseOrder j k).val ≤ (reverseOrder j l).val ↔ l ≤ k := by
    change reverseSlot j k.rev ≤ reverseSlot j l.rev ↔ _
    rw [(reverseSlot j).le_iff_le,Fin.rev_le_rev]
  have p (k) : j.val < (reverseOrder j k).val := (mem_back.mp (reverseOrder j k).property).1
  rw [Gap.score,tilt]
  symm
  apply sum_bij (fun k _ => prevSlot (reverseOrder j k).val)
  · intro k hk
    have a := (e k i).mpr (mem_Ici.mp hk)
    have b := p k
    simp only [backGap,mem_Ico,prevSlot,Fin.le_def,Fin.lt_def]
    omega
  · intro k _ l _ h
    have a := p k
    have b := p l
    apply (reverseOrder j).injective
    apply Subtype.ext
    have t := congrArg Fin.val h
    simp only [prevSlot] at t
    omega
  · intro l hl
    have a : j.val ≤ l ∧ l < (reverseOrder j i).val := mem_Ico.mp hl
    let u : Fin (n+1) := ⟨l.val+1,by omega⟩
    have b : u ∈ backSlots J j.val := mem_back.mpr
      ⟨by change j.val.val < l.val+1; omega,(mem_back.mp (reverseOrder j i).property).2⟩
    obtain ⟨k,hk⟩ := (reverseOrder j).surjective ⟨u,b⟩
    refine ⟨k,mem_Ici.mpr ((e k i).mp ?_),?_⟩
    · rw [hk]; change l.val+1 ≤ (reverseOrder j i).val.val; omega
    · rw [hk]; ext; simp [prevSlot,u]
  · intros; rfl

#print axioms front_score
#print axioms back_score
end
end LongRunVariance.Symbol.Propagation
