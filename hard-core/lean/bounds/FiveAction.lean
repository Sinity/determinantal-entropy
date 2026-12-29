import ShiftModel
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.Pi

/-!
# Real action of the integer transfer matrices

Rows in the certificate use left-associated sums. We first identify both
dot products with real finite sums, then commute the sums to justify matrix
products on arbitrary real columns.
-/

noncomputable section
namespace HardCoreTransfer.FiveLift

open IntShift

variable {m n : ℕ}

def vec (u : Fin n → ℤ) : Fin n → ℝ := fun i => u i

def row (u : Fin n → ℤ) : (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ j, (u j : ℝ) * x j
  map_add' x y := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    change (∑ j, (u j : ℝ) * (c * x j)) = c * ∑ j, (u j : ℝ) * x j
    simp only [Finset.mul_sum, mul_left_comm c]

def lin (A : Fin m → Fin n → ℤ) : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
  LinearMap.pi fun i => row (A i)

theorem row_apply (u : Fin n → ℤ) (x : Fin n → ℝ) :
    row u x = ∑ j, (u j : ℝ) * x j := rfl

theorem lin_apply (A : Fin m → Fin n → ℤ) (x : Fin n → ℝ) (i : Fin m) :
    lin A x i = row (A i) x := rfl

theorem row5_vec (u v : Fin 5 → ℤ) : row u (vec v) = (dot5 u v : ℝ) := by
  rw [row_apply, Fin.sum_univ_five]
  simp only [vec, dot5, Int.cast_add, Int.cast_mul]

theorem row11_vec (u v : Fin 11 → ℤ) : row u (vec v) = (dot11 u v : ℝ) := by
  rw [row_apply, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
    Fin.sum_univ_castSucc, Fin.sum_univ_eight]
  simp only [vec, dot11, Int.cast_add, Int.cast_mul]
  rfl

private theorem row_lin (u : Fin m → ℤ) (A : Fin m → Fin n → ℤ) (x : Fin n → ℝ) :
    row u (lin A x) = ∑ j, row u (vec fun i => A i j) * x j := by
  simp only [lin_apply, row_apply, vec, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem row11_lin (u : Fin 11 → ℤ) (A : Fin 11 → Fin n → ℤ) (x : Fin n → ℝ) :
    row u (lin A x) = row (fun j => dot11 u (fun i => A i j)) x := by
  rw [row_lin]
  simp only [row11_vec]
  rfl

theorem lin_mul11 (A : Fin m → Fin 11 → ℤ) (B : Fin 11 → Fin n → ℤ) (x : Fin n → ℝ) :
    lin (mul11 A B) x = lin A (lin B x) :=
  funext fun i => (row11_lin (A i) B x).symm

theorem lin_mul5 (A : Fin m → Fin 5 → ℤ) (B : Fin 5 → Fin n → ℤ) (x : Fin n → ℝ) :
    lin (mul5 A B) x = lin A (lin B x) := by
  funext i
  rw [lin_apply, lin_apply, row_lin]
  simp only [row5_vec]
  rfl

theorem row_scale (c : ℤ) (u : Fin n → ℤ) (x : Fin n → ℝ) :
    row (fun j => c * u j) x = (c : ℝ) * row u x := by
  simp only [row_apply, Int.cast_mul, Finset.mul_sum, mul_assoc]

theorem lin_scale (c : ℤ) (A : Fin m → Fin n → ℤ) (x : Fin n → ℝ) :
    lin (fun i j => c * A i j) x = (c : ℝ) • lin A x :=
  funext fun i => row_scale c (A i) x

theorem lin_add (A B : Fin m → Fin n → ℤ) (x : Fin n → ℝ) :
    lin (fun i j => A i j + B i j) x = lin A x + lin B x := by
  funext i
  simp only [Pi.add_apply, lin_apply, row_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]

theorem lin_sub (A B : Fin m → Fin n → ℤ) (x : Fin n → ℝ) :
    lin (fun i j => A i j - B i j) x = lin A x - lin B x := by
  funext i
  simp only [Pi.sub_apply, lin_apply, row_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]

theorem lin_zero (x : Fin n → ℝ) :
    lin (fun (_ : Fin m) (_ : Fin n) => 0) x = 0 := by
  funext i
  simp [lin_apply, row_apply]

end HardCoreTransfer.FiveLift
