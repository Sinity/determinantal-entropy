import LongRunVariance.RecordGain
import LongRunVariance.SlotRank

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset
variable {n : ℕ} {J : Mask n} {s : Fin (n+1) → ℤ} {r : Levels J}

lemma front_size (j : JumpSlot J) : (frontSlots J j.val).card ≤ j.val.val := by
  apply (card_le_card (filter_subset _ (Iio j.val))).trans
  exact (Fin.card_Iio j.val).le

lemma back_size (j : JumpSlot J) (h : ¬ later J j.val) :
    j.val.val + (backSlots J j.val).card = n := by
  have e : backSlots J j.val = Ioi j.val := by ext; simp [mem_back,h]
  rw [e,Fin.card_Ioi]
  omega

lemma front_first (j : JumpSlot J) (k : Fin (n+1))
    (e : k.val+(frontSlots J j.val).card = j.val.val) (pos : 0 < k.val) :
    prevSlot k ∈ jumps J := by
  by_contra g
  have h : prevSlot k ∈ frontSlots J j.val := by
    refine mem_front.mpr ⟨by simp only [prevSlot,Fin.lt_def]; omega,?_⟩
    intro l hl a
    have ne : l ≠ prevSlot k := by rintro rfl; contradiction
    have lt : l < k := by
      by_cases m : (frontSlots J j.val).card = 0
      · change l.val < k.val; omega
      let i : Fin (frontSlots J j.val).card := ⟨0,by omega⟩
      have b := (mem_front.mp (forward j i).property).2 l hl a
      have c := front_rank j i
      have d : i.val = 0 := rfl
      change l.val < k.val
      omega
    simp only [prevSlot,Fin.lt_def,ne_eq,Fin.ext_iff] at ne ⊢
    omega
  obtain ⟨i,hi⟩ := (forward j).surjective ⟨prevSlot k,h⟩
  have p := front_rank j i
  rw [hi] at p
  simp only [prevSlot] at p
  omega

lemma before_anchor (s : Fin (n+1) → ℤ) (y : Label n) (pres : Preserves ⟨J,r⟩ y)
    (j : JumpSlot J) (k : Fin (n+1)) (e : k.val+(frontSlots J j.val).card = j.val.val) :
    beforeLevel y.1.val s y.2 k = beforeLevel J s r j.val := by
  have a : beforeLevel J s r k = beforeLevel J s r j.val := by
    by_cases h : (frontSlots J j.val).card = 0
    · rw [show k = j.val by ext; omega]
    let i : Fin (frontSlots J j.val).card := ⟨0,by omega⟩
    have q := front_rank j i
    have v : i.val = 0 := rfl
    have g : (forward j i).val = k := Fin.ext (by omega)
    have m := (forward j i).property
    rw [g] at m
    have t := rise_free J s r (front_free m)
    rw [rise,front_plateau s r m] at t
    exact (sub_eq_zero.mp t).symm
  rw [← a]
  by_cases h : 0 < k.val
  · have g := front_first j k e h
    rw [before_prev _ _ _ k h,before_prev _ _ _ k h]
    exact keep_height s y pres _ g ⟨j.val,j.property,by simp only [prevSlot,Fin.lt_def]; omega⟩
  have no (K : Mask n) : ¬ ((jumps K).filter (· < k)).Nonempty := by
    rintro ⟨i,m⟩
    have lt := (mem_filter.mp m).2
    omega
  simp [beforeLevel,no]

#print axioms before_anchor
end
end LongRunVariance.Symbol.Propagation
