import LongRunVariance.ArrivalSlots

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset
variable {n : ℕ} {J : Mask n}

lemma split_sum (J : Mask n) (f : Fin (n+1) → ℝ) :
    (∑ i, f i) = (∑ i : JumpSlot J, f i.val) + ∑ i : FreeSlot J, f i.val := by
  apply Real.exp_injective
  rw [exp_add,exp_sum,exp_sum,exp_sum]
  exact split_slots J (fun i => exp (f i))

lemma free_slot_sum (h : (jumps J).Nonempty) (f : Fin (n+1) → ℝ) :
    (∑ i : FreeSlot J, f i.val) = ∑ j : JumpSlot J,
      ((∑ i, f (forward j i).val) + (∑ i, f (reverseOrder j i).val)) := by
  apply Real.exp_injective
  simp only [exp_sum,exp_add]
  exact slot_product h (fun i => exp (f i.val))

theorem arrival_sum (h : (jumps J).Nonempty) (f : Fin (n+1) → ℝ)
    (fixed : ∀ i ∈ jumps J, later J i → f i = 0) :
    (∑ i : Fin n, f i.castSucc) = ∑ j : JumpSlot J,
      ((∑ i, f (forward j i).val) + (∑ i, f (prevSlot (reverseOrder j i).val))) := by
  apply Real.exp_injective
  simp only [exp_sum,exp_add]
  exact arrival_product h (fun i => exp (f i)) (fun i a b => by rw [fixed i a b,exp_zero])

#print axioms arrival_sum
end
end LongRunVariance.Symbol.Propagation
