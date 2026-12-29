-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import Bandwidth.Haar

/-! # One layer hides the target

A state is a projection on the incoming coordinates I and the target. One layer adds k fresh pairs
(j, j'), rotates the coordinates I ⊕ J and reads them. The new state lives on the partners j' and
the target. For some rotation, the same for all states of a finite family, the expected variance of
the target is at least k/(k+3) times the old one, displays (14) and (15). -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Bandwidth
open Finset Matrix MeasureTheory
open scoped ComplexOrder

variable {I J V S : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]

/-- A real orthogonal projection. -/
structure Proj (K : Matrix V V ℝ) : Prop where
  symm : Kᵀ = K
  idem : K * K = K

lemma Proj.contr {K : Matrix V V ℝ} (h : Proj K) : Contr K := by
  have s : Kᴴ = K := by rw [conjTranspose_eq_transpose_of_trivial, h.symm]
  constructor
  · have := posSemidef_conjTranspose_mul_self K
    rwa [s, h.idem] at this
  · have := posSemidef_conjTranspose_mul_self (1 - K)
    rw [conjTranspose_sub, conjTranspose_one, s] at this
    convert this using 1
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, h.idem, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one]
    abel

/-- An isometric image of a projection together with a projection orthogonal to it. -/
lemma Proj.extend {P : Matrix V V ℝ} (hP : Proj P) {A : Matrix S V ℝ} {L : Matrix S S ℝ}
    (hA : Aᵀ * A = 1) (hL : Proj L) (h : L * A = 0) : Proj (A * P * Aᵀ + L) := by
  have h' : Aᵀ * L = 0 := by
    have := congrArg transpose h
    rwa [transpose_mul, hL.symm, transpose_zero] at this
  constructor
  · rw [transpose_add, transpose_mul, transpose_mul, transpose_transpose, hP.symm, hL.symm,
      Matrix.mul_assoc]
  · rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hL.idem]
    have a : A * P * Aᵀ * (A * P * Aᵀ) = A * P * Aᵀ := by
      calc _ = A * P * (Aᵀ * A) * P * Aᵀ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hA, Matrix.mul_one, Matrix.mul_assoc A P P, hP.idem]
    have b : A * P * Aᵀ * L = 0 := by rw [Matrix.mul_assoc, h', Matrix.mul_zero]
    have c : L * (A * P * Aᵀ) = 0 := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.zero_mul, Matrix.zero_mul]
    rw [a, b, c, add_zero, zero_add]

lemma Proj.schur {K : Matrix (I ⊕ V) (I ⊕ V) ℝ} (h : Proj K) {s : I → Bool}
    (h0 : pdet K.toBlocks₁₁ s ≠ 0) : Proj (schur K s) := by
  refine ⟨?_, schur_proj h.idem h0⟩
  have := (schur_pos h.contr.pos h.contr.layer.co h0).isHermitian
  rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this

/-- The variance of the target, whose probability is the last diagonal entry. -/
def var (P : Matrix (V ⊕ Unit) (V ⊕ Unit) ℝ) : ℝ :=
  P (Sum.inr ()) (Sum.inr ()) * (1 - P (Sum.inr ()) (Sum.inr ()))

/-- The column of the target in a projection. -/
lemma Proj.col {P : Matrix (V ⊕ Unit) (V ⊕ Unit) ℝ} (h : Proj P) :
    ∑ i, P (Sum.inl i) (Sum.inr ()) ^ 2 = var P := by
  have := congrFun (congrFun h.idem (Sum.inr ())) (Sum.inr ())
  rw [Matrix.mul_apply, Fintype.sum_sum_type] at this
  simp only [univ_unique, sum_singleton] at this
  have e : ∀ i, P (Sum.inr ()) (Sum.inl i) = P (Sum.inl i) (Sum.inr ()) := fun i =>
    congrFun (congrFun h.symm (Sum.inl i)) (Sum.inr ())
  simp only [e] at this
  rw [var, mul_one_sub, eq_sub_iff_add_eq]
  simpa only [sq] using this

lemma Proj.var_nonneg {P : Matrix (V ⊕ Unit) (V ⊕ Unit) ℝ} (h : Proj P) : 0 ≤ var P := by
  rw [← h.col]; exact sum_nonneg fun i _ => sq_nonneg _

/-! ## The layer -/

/-- The old state inside the layer, the target staying where it is. -/
def old (U : O (I ⊕ J)) : Matrix ((I ⊕ J) ⊕ (J ⊕ Unit)) (I ⊕ Unit) ℝ :=
  fromRows (U.1ᵀ * fromBlocks 1 0 0 0) (fromBlocks 0 0 0 1)

/-- The fresh pairs, not normalized. -/
def fresh (U : O (I ⊕ J)) : Matrix ((I ⊕ J) ⊕ (J ⊕ Unit)) J ℝ :=
  fromRows (U.1ᵀ * fromRows 0 1) (fromRows 1 0)

/-- The kernel on the layer, the partners and the target. -/
def small (P : Matrix (I ⊕ Unit) (I ⊕ Unit) ℝ) (U : O (I ⊕ J)) :
    Matrix ((I ⊕ J) ⊕ (J ⊕ Unit)) ((I ⊕ J) ⊕ (J ⊕ Unit)) ℝ :=
  old U * P * (old U)ᵀ + (1 / 2 : ℝ) • (fresh U * (fresh U)ᵀ)

lemma old_iso (U : O (I ⊕ J)) : (old U)ᵀ * old U = 1 := by
  rw [old, transpose_fromRows, fromCols_mul_fromRows, transpose_mul, transpose_transpose,
    Matrix.mul_assoc, cancel_right]
  simp [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add]

lemma fresh_iso (U : O (I ⊕ J)) : (fresh U)ᵀ * fresh U = (2 : ℝ) • 1 := by
  rw [fresh, transpose_fromRows, fromCols_mul_fromRows, transpose_mul, transpose_transpose,
    Matrix.mul_assoc, cancel_right]
  simp only [transpose_fromRows, fromCols_mul_fromRows, transpose_zero, transpose_one,
    Matrix.mul_zero, Matrix.mul_one, zero_add, add_zero]
  module

lemma fresh_old (U : O (I ⊕ J)) : (fresh U)ᵀ * old U = 0 := by
  rw [fresh, old, transpose_fromRows, fromCols_mul_fromRows, transpose_mul, transpose_transpose,
    Matrix.mul_assoc, cancel_right]
  ext i (j | j) <;> simp [Matrix.mul_apply]

lemma fresh_proj (U : O (I ⊕ J)) : Proj ((1 / 2 : ℝ) • (fresh U * (fresh U)ᵀ)) := by
  constructor
  · rw [transpose_smul, transpose_mul, transpose_transpose]
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (fresh U)ᵀ, fresh_iso, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      smul_smul]
    norm_num

lemma small_proj {P : Matrix (I ⊕ Unit) (I ⊕ Unit) ℝ} (hP : Proj P) (U : O (I ⊕ J)) :
    Proj (small P U) :=
  hP.extend (old_iso U) (fresh_proj U) (by
    rw [Matrix.smul_mul, Matrix.mul_assoc, fresh_old, Matrix.mul_zero, smul_zero])

/-- The kernel on the layer before the rotation. -/
def inner (P : Matrix (I ⊕ Unit) (I ⊕ Unit) ℝ) : Matrix (I ⊕ J) (I ⊕ J) ℝ :=
  fromBlocks P.toBlocks₁₁ 0 0 ((1 / 2 : ℝ) • 1)

lemma small_eq (P : Matrix (I ⊕ Unit) (I ⊕ Unit) ℝ) (U : O (I ⊕ J)) :
    small P U = fromBlocks (rot (inner P) U)
      (U.1ᵀ * fromBlocks 0 P.toBlocks₁₂ ((1 / 2 : ℝ) • 1) 0)
      (fromBlocks 0 ((1 / 2 : ℝ) • 1) P.toBlocks₂₁ 0 * U.1)
      (fromBlocks ((1 / 2 : ℝ) • 1) 0 0 P.toBlocks₂₂) := by
  let X : Matrix (I ⊕ J) (I ⊕ Unit) ℝ := fromBlocks 1 0 0 0
  let Y : Matrix (J ⊕ Unit) (I ⊕ Unit) ℝ := fromBlocks 0 0 0 1
  let A : Matrix (I ⊕ J) J ℝ := fromRows 0 1
  let B : Matrix (J ⊕ Unit) J ℝ := fromRows 1 0
  have e1 : old U * P * (old U)ᵀ = fromBlocks (U.1ᵀ * (X * P * Xᵀ) * U.1) (U.1ᵀ * (X * P * Yᵀ))
      (Y * P * Xᵀ * U.1) (Y * P * Yᵀ) := by
    rw [old, transpose_fromRows, fromRows_mul, fromRows_mul_fromCols, transpose_mul,
      transpose_transpose]
    simp only [X, Y, Matrix.mul_assoc]
  have e2 : fresh U * (fresh U)ᵀ = fromBlocks (U.1ᵀ * (A * Aᵀ) * U.1) (U.1ᵀ * (A * Bᵀ))
      (B * Aᵀ * U.1) (B * Bᵀ) := by
    rw [fresh, transpose_fromRows, fromRows_mul_fromCols, transpose_mul, transpose_transpose]
    simp only [A, B, Matrix.mul_assoc]
  have p : P = fromBlocks P.toBlocks₁₁ P.toBlocks₁₂ P.toBlocks₂₁ P.toBlocks₂₂ :=
    (fromBlocks_toBlocks P).symm
  have x1 : X * P * Xᵀ = fromBlocks P.toBlocks₁₁ 0 0 0 := by
    conv_lhs => rw [p]
    simp [X, fromBlocks_transpose, fromBlocks_multiply]
  have x2 : X * P * Yᵀ = fromBlocks 0 P.toBlocks₁₂ 0 0 := by
    conv_lhs => rw [p]
    simp [X, Y, fromBlocks_transpose, fromBlocks_multiply]
  have x3 : Y * P * Xᵀ = fromBlocks 0 0 P.toBlocks₂₁ 0 := by
    conv_lhs => rw [p]
    simp [X, Y, fromBlocks_transpose, fromBlocks_multiply]
  have x4 : Y * P * Yᵀ = fromBlocks 0 0 0 P.toBlocks₂₂ := by
    conv_lhs => rw [p]
    simp [Y, fromBlocks_transpose, fromBlocks_multiply]
  have a1 : A * Aᵀ = fromBlocks 0 0 0 1 := by
    ext (i | i) (j | j) <;> simp [A, transpose_fromRows]
  have a2 : A * Bᵀ = fromBlocks 0 0 1 0 := by
    ext (i | i) (j | j) <;> simp [A, B, transpose_fromRows]
  have a3 : B * Aᵀ = fromBlocks 0 1 0 0 := by
    ext (i | i) (j | j) <;> simp [A, B, transpose_fromRows]
  have a4 : B * Bᵀ = fromBlocks 1 0 0 0 := by
    ext (i | i) (j | j) <;> simp [B, transpose_fromRows]
  rw [small, e1, e2, x1, x2, x3, x4, a1, a2, a3, a4, fromBlocks_smul, fromBlocks_add, rot, inner]
  congr 1
  · rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.add_mul, ← Matrix.mul_add, fromBlocks_smul,
      fromBlocks_add]
    simp
  · rw [← Matrix.mul_smul, ← Matrix.mul_add, fromBlocks_smul, fromBlocks_add]
    simp
  · rw [← Matrix.smul_mul, ← Matrix.add_mul, fromBlocks_smul, fromBlocks_add]
    simp
  · rw [fromBlocks_smul, fromBlocks_add]
    simp

lemma small_layer (P : Matrix (I ⊕ Unit) (I ⊕ Unit) ℝ) (U : O (I ⊕ J)) :
    (small P U).toBlocks₁₁ = rot (inner P) U := by rw [small_eq, toBlocks_fromBlocks₁₁]

/-- The column of the target in the layer. -/
lemma small_col (P : Matrix (I ⊕ Unit) (I ⊕ Unit) ℝ) (U : O (I ⊕ J)) :
    (fun i => small P U (Sum.inl i) (Sum.inr (Sum.inr ()))) =
      U.1ᵀ *ᵥ Sum.elim (fun i => P (Sum.inl i) (Sum.inr ())) 0 := by
  ext i
  rw [small_eq, fromBlocks_apply₁₂, Matrix.mul_apply, mulVec, dotProduct]
  refine sum_congr rfl fun j _ => ?_
  rcases j with j | j <;> simp [toBlocks₁₂]

lemma small_target (P : Matrix (I ⊕ Unit) (I ⊕ Unit) ℝ) (U : O (I ⊕ J)) :
    small P U (Sum.inr (Sum.inr ())) (Sum.inr (Sum.inr ())) = P (Sum.inr ()) (Sum.inr ()) := by
  rw [small_eq, fromBlocks_apply₂₂, fromBlocks_apply₂₂]; rfl

/-! ## The midpoint -/

/-- The unit vector on the incoming coordinates that separates the two values of the target. -/
def dir (P : Matrix (I ⊕ Unit) (I ⊕ Unit) ℝ) (i : I) : ℝ :=
  (√(var P))⁻¹ * P (Sum.inl i) (Sum.inr ())

/-- The kernel of the midpoint of the two laws. -/
def mid (P : Matrix (I ⊕ Unit) (I ⊕ Unit) ℝ) : Matrix (I ⊕ J) (I ⊕ J) ℝ :=
  fromBlocks (P.toBlocks₁₁ + (P (Sum.inr ()) (Sum.inr ()) - 1 / 2) • vecMulVec (dir P) (dir P)) 0 0
    ((1 / 2 : ℝ) • 1)

def wid (P : Matrix (I ⊕ Unit) (I ⊕ Unit) ℝ) : Matrix (I ⊕ J) (Unit ⊕ J) ℝ :=
  fromBlocks (replicateCol Unit (dir P)) 0 0 1

section mid
variable {P : Matrix (I ⊕ Unit) (I ⊕ Unit) ℝ} (hP : Proj P) (h0 : 0 < var P)
include hP h0

lemma dir_unit : dir P ⬝ᵥ dir P = 1 := by
  have h := hP.col
  have s := Real.mul_self_sqrt h0.le
  have s0 : √(var P) ≠ 0 := (Real.sqrt_pos.mpr h0).ne'
  have : dir P ⬝ᵥ dir P = (√(var P))⁻¹ * (√(var P))⁻¹ * ∑ i, P (Sum.inl i) (Sum.inr ()) ^ 2 := by
    rw [dotProduct, mul_sum]
    exact sum_congr rfl fun i _ => by rw [dir]; ring
  rw [this, h]
  nth_rewrite 3 [← s]
  field_simp

lemma dir_col : (fun i => P (Sum.inl i) (Sum.inr ())) = √(var P) • dir P := by
  have s0 : √(var P) ≠ 0 := (Real.sqrt_pos.mpr h0).ne'
  ext i
  rw [Pi.smul_apply, dir, smul_eq_mul, mul_inv_cancel_left₀ s0]

lemma dir_eig : P.toBlocks₁₁ *ᵥ dir P = (1 - P (Sum.inr ()) (Sum.inr ())) • dir P := by
  have s0 : √(var P) ≠ 0 := (Real.sqrt_pos.mpr h0).ne'
  have a : P.toBlocks₁₁ *ᵥ (fun i => P (Sum.inl i) (Sum.inr ())) =
      (1 - P (Sum.inr ()) (Sum.inr ())) • fun i => P (Sum.inl i) (Sum.inr ()) := by
    ext i
    have := congrFun (congrFun hP.idem (Sum.inl i)) (Sum.inr ())
    rw [Matrix.mul_apply, Fintype.sum_sum_type] at this
    simp only [univ_unique, sum_singleton] at this
    simp only [mulVec, dotProduct, toBlocks₁₁, of_apply, Pi.smul_apply, smul_eq_mul]
    rw [show (default : Unit) = () from rfl] at this
    linarith
  rw [dir_col hP h0, mulVec_smul, smul_comm] at a
  exact smul_right_injective _ s0 a

lemma dir_sq : P.toBlocks₁₁ * P.toBlocks₁₁ =
    P.toBlocks₁₁ - var P • vecMulVec (dir P) (dir P) := by
  ext i j
  have := congrFun (congrFun hP.idem (Sum.inl i)) (Sum.inl j)
  rw [Matrix.mul_apply, Fintype.sum_sum_type] at this
  simp only [univ_unique, sum_singleton] at this
  have c (i : I) : P (Sum.inl i) (Sum.inr ()) = √(var P) * dir P i :=
    congrFun (dir_col hP h0) i
  have r : P (Sum.inr ()) (Sum.inl j) = P (Sum.inl j) (Sum.inr ()) :=
    congrFun (congrFun hP.symm (Sum.inl j)) (Sum.inr ())
  rw [show (default : Unit) = () from rfl, r, c, c] at this
  rw [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  simp only [toBlocks₁₁, of_apply]
  have s := Real.mul_self_sqrt h0.le
  linear_combination this - dir P i * dir P j * s

omit hP h0 [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
lemma blocks_sub (A A' : Matrix I I ℝ) (B B' : Matrix I J ℝ) (C C' : Matrix J I ℝ)
    (D D' : Matrix J J ℝ) : fromBlocks A B C D - fromBlocks A' B' C' D' =
      fromBlocks (A - A') (B - B') (C - C') (D - D') := by
  ext (i | i) (j | j) <;> rfl

lemma half_mid : Half (mid P : Matrix (I ⊕ J) (I ⊕ J) ℝ) (wid P) := by
  set p := P (Sum.inr ()) (Sum.inr ()) with hp
  have u := dir_unit hP h0
  have g := dir_eig hP h0
  have q := dir_sq hP h0
  have t : P.toBlocks₁₁ᵀ = P.toBlocks₁₁ := by
    ext i j; exact congrFun (congrFun hP.symm (Sum.inl i)) (Sum.inl j)
  have V1 : P.toBlocks₁₁ * vecMulVec (dir P) (dir P) = (1 - p) • vecMulVec (dir P) (dir P) := by
    rw [mul_vecMulVec, g, smul_vecMulVec]
  have V2 : vecMulVec (dir P) (dir P) * P.toBlocks₁₁ = (1 - p) • vecMulVec (dir P) (dir P) := by
    have := congrArg transpose V1
    rwa [transpose_mul, t, transpose_smul, transpose_vecMulVec] at this
  have V3 : vecMulVec (dir P) (dir P) * vecMulVec (dir P) (dir P) = vecMulVec (dir P) (dir P) := by
    rw [vecMulVec_mul_vecMulVec, u, one_smul]
  have vp : var P = p * (1 - p) := rfl
  constructor
  · rw [mid, fromBlocks_transpose, transpose_add, t, transpose_smul, transpose_vecMulVec]
    simp
  · rw [wid, fromBlocks_transpose, fromBlocks_multiply, ← fromBlocks_one]
    congr 1
    · ext i j
      simpa [Matrix.mul_apply, dotProduct] using u
    all_goals simp
  · rw [mid, wid, fromBlocks_multiply, fromBlocks_smul]
    congr 1
    · ext i j
      have e := congrFun g i
      simp only [Matrix.zero_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.add_apply,
        Matrix.smul_apply, replicateCol_apply, smul_eq_mul, Matrix.zero_apply]
      have a : (P.toBlocks₁₁ * replicateCol Unit (dir P)) i j = (1 - p) * dir P i := e
      have b : (vecMulVec (dir P) (dir P) * replicateCol Unit (dir P)) i j = dir P i := by
        have : (vecMulVec (dir P) (dir P) * replicateCol Unit (dir P)) i j =
          dir P i * (dir P ⬝ᵥ dir P) := by
          rw [Matrix.mul_apply, dotProduct, mul_sum]
          exact sum_congr rfl fun k _ => by rw [vecMulVec_apply, replicateCol_apply]; ring
        rw [this, u, mul_one]
      rw [a, b, ← hp]; ring
    all_goals simp
  · rw [mid, wid, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, blocks_sub,
      fromBlocks_smul]
    congr 1
    · have : replicateCol Unit (dir P) * (replicateCol Unit (dir P))ᵀ =
          vecMulVec (dir P) (dir P) := by rw [vecMulVec_eq Unit]; rfl
      simp only [transpose_zero, Matrix.mul_zero, add_zero, this]
      generalize vecMulVec (dir P) (dir P) = V at *
      generalize P.toBlocks₁₁ = A at *
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, q, Matrix.mul_smul, V1, Matrix.smul_mul,
        V2, Matrix.smul_mul, Matrix.mul_smul, V3, vp]
      module
    · simp
    · simp
    · simp only [Matrix.zero_mul, zero_add, transpose_one, Matrix.mul_one, Matrix.mul_smul]
      module

end mid

end Bandwidth
