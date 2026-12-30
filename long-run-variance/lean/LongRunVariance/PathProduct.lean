import LongRunVariance.Products

noncomputable section
namespace LongRunVariance.Symbol
set_option maxHeartbeats 1600000
open Finset

variable {X Y : Type} {n : ℕ}

def pathWeight (q : X → ℝ) (p : Y → ℝ) (z : (Fin (n+1) → X) × (Fin n → Y)) :=
  inputMass q z.1 * inputMass p z.2

def pathValue (v : X → ℝ) (y : Y → ℝ) (z : (Fin (n+1) → X) × (Fin n → Y)) :=
  linearOutput v (fun j : Fin (n+1) => basis (n+1) j.val) z.1 +
  linearOutput y (fun j : Fin n => basis (n+1) j.val - basis (n+1) (j.val+1)) z.2

lemma product_one (q : X → ℝ) (h : HasSum q 1) (m : ℕ) :
    HasSum (fun x : Fin m → X => inputMass q x) 1 := by
  simpa only [inputMass,prod_const_one] using
    tensor_sum (fun _ : Fin m => q) (fun _ => 1) (fun _ => h)

/-- The two sums allow any countable coding of the step and edge
variables. Only positivity after collecting equal outputs is required. -/
theorem internal_of_mass (B : Symbol) {q v : X → ℝ} {p y : Y → ℝ}
    (hq : HasSum q 1) (hp : HasSum p 1) (tq : transforms q v B.q) (tp : transforms p y B.p)
    {Z : Type} [Countable Z] (out : ((Fin (n+1) → X) × (Fin n → Y)) → Z)
    (embed : Z → Fin (n+1) → ℝ) (form : ∀ z, embed (out z) = pathValue v y z)
    (pos : ∀ a, 0 ≤ fiberMass (pathWeight q p) out a) : B.Internal n := by
  have one : HasSum (pathWeight (n := n) q p) 1 := by
    have a := product_one q hq (n+1)
    have b := product_one p hp n
    unfold pathWeight
    simpa only [mul_one] using! a.mul b (summable_mul_of_summable_norm
      a.summable.norm b.summable.norm)
  apply signed_image _ out embed one pos
  intro L
  have a := tensor_transform tq (fun j : Fin (n+1) => basis (n+1) j.val) L
  have b := tensor_transform tp
    (fun j : Fin n => basis (n+1) j.val - basis (n+1) (j.val+1)) L
  have g := complex_pair a b
  convert g using 1
  · funext z
    rw [form,pathValue,pathWeight,map_add,Complex.ofReal_add,add_mul,Complex.exp_add]
    simp only [Complex.real_smul,Complex.ofReal_mul]
    ring
  · rw [Fin.prod_univ_eq_prod_range (fun j => B.q (L (basis (n+1) j))) (n+1),
      Fin.prod_univ_eq_prod_range (fun j => B.p (L (basis (n+1) j - basis (n+1) (j+1)))) n,
      prod_range_succ,prod_mul_distrib]
    simp only [map_sub]
    ring

#print axioms internal_of_mass
end LongRunVariance.Symbol
