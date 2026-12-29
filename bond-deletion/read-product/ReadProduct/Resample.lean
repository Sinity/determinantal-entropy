import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Resampling a coordinate of a finite product

Pair each configuration with a fresh value of one block. Swapping the two
values of this block preserves the weight of the pair, even at zero masses.
This gives an expectation identity for arbitrary tests on the product.
-/

namespace ReadProduct
open Finset Function

variable {B : Type} [Fintype B] [DecidableEq B] {Ω : B → Type} [∀ b, Fintype (Ω b)]
  {R : Type*} [CommSemiring R] {p : (b : B) → Ω b → R}

/-- The product table is normalized, including for no blocks. -/
theorem product_total (hprob : ∀ b, ∑ t, p b t = 1) :
    (∑ x : (b : B) → Ω b, ∏ b, p b (x b)) = 1 := by
  rw [← Fintype.prod_sum p]
  simp [hprob]

omit [∀ b, Fintype (Ω b)] in
private theorem swap_weight (p : (b : B) → Ω b → R) (b : B) (x : ∀ j, Ω j) (t : Ω b) :
    (∏ j, p j (x j)) * p b t = (∏ j, p j (update x b t j)) * p b (x b) := by
  have he : (∏ j ∈ univ.erase b, p j (update x b t j)) = ∏ j ∈ univ.erase b, p j (x j) := by
    refine prod_congr rfl fun j hj => ?_
    rw [update_of_ne (mem_erase.mp hj).1]
  rw [← mul_prod_erase univ (fun j => p j (x j)) (mem_univ b),
      ← mul_prod_erase univ (fun j => p j (update x b t j)) (mem_univ b), he, update_self]
  ac_rfl

/-- Inserting a fresh independent copy of block `b` does not change a product average.
Only the resampled block needs to be normalized in this identity. -/
theorem sum_resample (b : B) (hprob : ∑ t, p b t = 1) (g : (∀ j, Ω j) → R) :
    (∑ x : ∀ j, Ω j, (∏ j, p j (x j)) * ∑ t, p b t * g (update x b t)) =
      ∑ x : ∀ j, Ω j, (∏ j, p j (x j)) * g x := by
  let swap : (∀ j, Ω j) × Ω b → (∀ j, Ω j) × Ω b :=
    fun z => (update z.1 b z.2, z.1 b)
  have inv : Involutive swap := by
    rintro ⟨x, t⟩
    simp [swap]
  calc
    _ = ∑ x : ∀ j, Ω j, ∑ t, (∏ j, p j (x j)) * p b t * g (update x b t) := by
      simp only [mul_sum, mul_assoc]
    _ = ∑ x : ∀ j, Ω j, ∑ t, (∏ j, p j (x j)) * p b t * g x := by
      rw [← sum_product', ← sum_product']
      refine Finset.sum_equiv (⟨swap, swap, inv, inv⟩ : Equiv.Perm _) (by simp) ?_
      rintro ⟨x, t⟩ _
      exact congrArg (· * g (update x b t)) (swap_weight p b x t)
    _ = _ := by
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_mul, ← mul_sum, hprob, mul_one]

end ReadProduct
