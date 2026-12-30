import LongRunVariance.DependentProduct

namespace LongRunVariance.Symbol
noncomputable section
open Finset

theorem slot_sum {ι : Type} [Fintype ι] (X : ι → Type)
    (f : ∀ i, X i → ℝ) (c : ι → ℝ) (h : ∀ i, HasSum (f i) (c i)) :
    HasSum (fun x : ∀ i, X i => ∏ i, f i (x i)) (∏ i, c i) := by
  let e := (Fintype.equivFin ι).symm
  let u := Equiv.piCongrLeft X e
  have g := dependent_product (fun i => X (e i)) (fun i => f (e i)) (fun i => c (e i))
    (fun i => h (e i))
  rw [← e.prod_comp c]
  apply u.hasSum_iff.mp
  refine g.congr_fun ?_
  intro x
  rw [Function.comp_apply,← e.prod_comp (fun j => f j (u x j))]
  have p : (fun i => u x (e i)) = x := u.symm_apply_apply x
  exact prod_congr rfl fun i _ => congrArg (f (e i)) (congrFun p i)

#print axioms slot_sum
end
end LongRunVariance.Symbol
