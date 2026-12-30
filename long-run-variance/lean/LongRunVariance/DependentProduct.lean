import LongRunVariance.Products

noncomputable section
namespace LongRunVariance.Symbol
open Finset

theorem dependent_product {n : ℕ} (X : Fin n → Type)
    (f : ∀ i, X i → ℝ) (c : Fin n → ℝ) (h : ∀ i, HasSum (f i) (c i)) :
    HasSum (fun x : ∀ i, X i => ∏ i, f i (x i)) (∏ i, c i) := by
  induction n with
  | zero =>
    simpa using (hasSum_fintype (fun x : ∀ i, X i => ∏ i, f i (x i)))
  | succ n ih =>
    let e := Fin.consEquiv X
    apply e.hasSum_iff.mp
    have g := ih (fun i => X i.succ) (fun i => f i.succ) (fun i => c i.succ) (fun i => h i.succ)
    have s := summable_mul_of_summable_norm (h 0).summable.norm g.summable.norm
    have a := (h 0).mul g s
    rw [Fin.prod_univ_succ c]
    convert a using 1
    funext x
    rw [Function.comp_apply,Fin.prod_univ_succ]
    simp [e]

#print axioms dependent_product
end LongRunVariance.Symbol
