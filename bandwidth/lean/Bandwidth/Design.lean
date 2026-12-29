-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Finite sums in place of spherical moments

For a symmetric matrix C with C² = 1, signed sums of the powers (yᵀCy)² and (yᵀCy)³ over the vectors
e_i, e_i ± e_j and e_i ± e_j ± e_k depend on the trace of C only. The same sums at C = 1 are the
sums of |y|⁴ and |y|⁶. -/
noncomputable section
namespace Bandwidth
open Finset Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The quadratic form of C. -/
def quad (C : Matrix ι ι ℝ) (y : ι → ℝ) : ℝ := y ⬝ᵥ C *ᵥ y

def sg (b : Bool) : ℝ := if b then 1 else -1

abbrev e (i : ι) : ι → ℝ := Pi.single i 1

lemma bil (C : Matrix ι ι ℝ) (i j : ι) : e i ⬝ᵥ C *ᵥ e j = C i j := by simp

variable {C : Matrix ι ι ℝ}

lemma quad_one (C : Matrix ι ι ℝ) (i : ι) : quad C (e i) = C i i := bil C i i

lemma quad_two (hC : C.IsSymm) (i j : ι) (b : Bool) :
    quad C (e i + sg b • e j) = C i i + C j j + 2 * sg b * C i j := by
  have s : sg b * sg b = 1 := by cases b <;> norm_num [sg]
  simp only [quad, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct, bil, smul_eq_mul]
  rw [hC.apply i j]
  linear_combination C j j * s

lemma quad_three (hC : C.IsSymm) (i j k : ι) (b c : Bool) :
    quad C (e i + sg b • e j + sg c • e k) = C i i + C j j + C k k + 2 * sg b * C i j +
      2 * sg c * C i k + 2 * sg b * sg c * C j k := by
  have s : sg b * sg b = 1 := by cases b <;> norm_num [sg]
  have t : sg c * sg c = 1 := by cases c <;> norm_num [sg]
  simp only [quad, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct, bil, smul_eq_mul]
  rw [hC.apply i j, hC.apply i k, hC.apply j k]
  linear_combination C j j * s + C k k * t

section sums
variable (hC : C.IsSymm) (h1 : C * C = 1)
include hC h1

lemma row_sum (i : ι) : ∑ j, C i j ^ 2 = 1 := by
  have := congrFun (congrFun h1 i) i
  rw [Matrix.mul_apply, one_apply_eq] at this
  rw [← this]
  exact sum_congr rfl fun j _ => by rw [hC.apply i j, sq]

lemma col_sum (j : ι) : ∑ i, C i j ^ 2 = 1 := by
  rw [← row_sum hC h1 j]
  exact sum_congr rfl fun i _ => by rw [hC.apply i j]

lemma triple_sum : ∑ i, ∑ j, ∑ k, C i j * C i k * C j k = C.trace := by
  have : ∀ i j, ∑ k, C i j * C i k * C j k = C i j * (1 : Matrix ι ι ℝ) i j := fun i j => by
    rw [← h1, Matrix.mul_apply, mul_sum]
    exact sum_congr rfl fun k _ => by rw [hC.apply j k]; ring
  simp only [this, Matrix.one_apply, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]
  rfl

/-- The fourth order identity. -/
theorem design_two : ∑ i, ∑ j, ∑ b, quad C (e i + sg b • e j) ^ 2 -
    4 * Fintype.card ι * ∑ i, quad C (e i) ^ 2 = 4 * C.trace ^ 2 + 8 * Fintype.card ι := by
  have a : ∀ i j, ∑ b, quad C (e i + sg b • e j) ^ 2 =
      2 * C i i ^ 2 + 2 * C j j ^ 2 + 4 * (C i i * C j j) + 8 * C i j ^ 2 := fun i j => by
    simp only [quad_two hC]
    simp only [Fintype.sum_bool, sg, ite_true, Bool.false_eq_true, ite_false]
    ring
  have t : ∑ i, C i i = C.trace := rfl
  simp only [a, quad_one, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, t,
    ← sum_mul, row_sum hC h1]
  ring

/-- The sixth order identity. -/
theorem design_three : ∑ i, ∑ j, ∑ k, ∑ b, ∑ c, quad C (e i + sg b • e j + sg c • e k) ^ 3 -
    6 * Fintype.card ι * ∑ i, ∑ j, ∑ b, quad C (e i + sg b • e j) ^ 3 +
    12 * (Fintype.card ι : ℝ) ^ 2 * ∑ i, quad C (e i) ^ 3 =
      24 * C.trace ^ 3 + (144 * Fintype.card ι + 192) * C.trace := by
  have t : ∑ i, C i i = C.trace := rfl
  have a : ∀ i j, ∑ b, quad C (e i + sg b • e j) ^ 3 =
      2 * C i i ^ 3 + 2 * C j j ^ 3 + 6 * (C i i ^ 2 * C j j) + 6 * (C i i * C j j ^ 2) +
        24 * (C i i * C i j ^ 2) + 24 * (C j j * C i j ^ 2) := fun i j => by
    simp only [quad_two hC]
    simp only [Fintype.sum_bool, sg, ite_true, Bool.false_eq_true, ite_false]
    ring
  have b : ∀ i j k, ∑ b, ∑ c, quad C (e i + sg b • e j + sg c • e k) ^ 3 =
      4 * C i i ^ 3 + 4 * C j j ^ 3 + 4 * C k k ^ 3 +
      12 * (C i i ^ 2 * C j j) + 12 * (C i i ^ 2 * C k k) + 12 * (C i i * C j j ^ 2) +
      12 * (C j j ^ 2 * C k k) + 12 * (C i i * C k k ^ 2) + 12 * (C j j * C k k ^ 2) +
      24 * (C i i * C j j * C k k) +
      48 * (C i i * C i j ^ 2) + 48 * (C i i * C i k ^ 2) + 48 * (C i i * C j k ^ 2) +
      48 * (C j j * C i j ^ 2) + 48 * (C j j * C i k ^ 2) + 48 * (C j j * C j k ^ 2) +
      48 * (C k k * C i j ^ 2) + 48 * (C k k * C i k ^ 2) + 48 * (C k k * C j k ^ 2) +
      192 * (C i j * C i k * C j k) := fun i j k => by
    simp only [quad_three hC]
    simp only [Fintype.sum_bool, sg, ite_true, Bool.false_eq_true, ite_false]
    ring
  have s1 : ∑ i, ∑ j, C j j * C i j ^ 2 = C.trace := by
    rw [sum_comm]; simp only [← mul_sum, col_sum hC h1, mul_one, t]
  have s2 : ∑ i, ∑ _j : ι, ∑ k, C k k * C i k ^ 2 = Fintype.card ι * C.trace := by
    simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, s1]
  have s3 : ∑ i, ∑ j, (Fintype.card ι : ℝ) * C j j * C i j ^ 2 = Fintype.card ι * C.trace := by
    simp only [mul_assoc, ← mul_sum, s1]
  simp only [a, b, quad_one, sum_add_distrib, ← mul_sum, triple_sum hC h1, s1, s2]
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, ← sum_mul, t, row_sum hC h1, mul_one]
  ring_nf
  rw [s3]
  ring

end sums

lemma quad_id (y : ι → ℝ) : quad (1 : Matrix ι ι ℝ) y = y ⬝ᵥ y := by rw [quad, one_mulVec]

omit [DecidableEq ι] in
lemma quad_smul (C : Matrix ι ι ℝ) (c : ℝ) (y : ι → ℝ) : quad C (c • y) = c ^ 2 * quad C y := by
  simp only [quad, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring

end Bandwidth
