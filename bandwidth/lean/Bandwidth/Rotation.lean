-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import Bandwidth.Count
import Bandwidth.Design
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-! # Averaging a known rotation

Displays (12) and (13). M has eigenvalue 1/2 on the range of an isometry W and is a projection on
the complement. The rotation is uniform on the orthogonal group (Haar measure). Reflections in the
range of W show that the average of (yᵀCy)^j depends on |y| only, and the finite sums of
`Design.lean` give its value for j = 1, 2, 3. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Bandwidth
open Finset Matrix MeasureTheory
open scoped ComplexOrder

variable {Q ι : Type*} [Fintype Q] [DecidableEq Q] [Fintype ι] [DecidableEq ι]

structure Half (M : Matrix Q Q ℝ) (W : Matrix Q ι ℝ) : Prop where
  symm : Mᵀ = M
  iso : Wᵀ * W = 1
  half : M * W = (1 / 2 : ℝ) • W
  defect : M - M * M = (1 / 4 : ℝ) • (W * Wᵀ)

/-- The matrix C in (12). -/
def involution (M : Matrix Q Q ℝ) (W : Matrix Q ι ℝ) (s : Q → Bool) : Matrix ι ι ℝ :=
  (1 / 2 : ℝ) • (Wᵀ * (M - zeros s)⁻¹ * W)

variable {M : Matrix Q Q ℝ} {W : Matrix Q ι ℝ}

lemma zeros_symm (s : Q → Bool) : (zeros s : Matrix Q Q ℝ)ᵀ = zeros s := by
  rw [zeros, diagonal_transpose]

lemma Half.core_symm (h : Half M W) (s : Q → Bool) : ((M - zeros s)⁻¹)ᵀ = (M - zeros s)⁻¹ := by
  rw [transpose_nonsing_inv, transpose_sub, h.symm, zeros_symm]

lemma Half.inv_symm (h : Half M W) (s : Q → Bool) : (involution M W s).IsSymm := by
  rw [IsSymm, involution, transpose_smul, transpose_mul, transpose_mul, transpose_transpose,
    h.core_symm, Matrix.mul_assoc]

/-- C² = 1. -/
lemma Half.inv_sq (h : Half M W) {s : Q → Bool} (h0 : pdet M s ≠ 0) :
    involution M W s * involution M W s = 1 := by
  have sand := core_sandwich h0
  have l := Matrix.nonsing_inv_mul _ (core_unit h0)
  have hs := h.core_symm s
  rw [involution]
  set N := (M - zeros s)⁻¹
  have a : N * zeros s * W = (1 / 2 : ℝ) • (N * W) - W := by
    have : N * (M - zeros s) * W = W := by rw [l, Matrix.one_mul]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc N M W, h.half, Matrix.mul_smul] at this
    exact eq_sub_of_add_eq (sub_eq_iff_eq_add'.mp this).symm
  have b : Wᵀ * (zeros s * N) = (1 / 2 : ℝ) • (Wᵀ * N) - Wᵀ := by
    have := congrArg transpose a
    rw [transpose_mul, transpose_mul, transpose_sub, transpose_smul, transpose_mul, zeros_symm, hs]
      at this
    exact this
  have c : W * Wᵀ = (4 : ℝ) • (M - M * M) := by rw [h.defect, smul_smul]; norm_num
  calc _ = (1 / 4 : ℝ) • (Wᵀ * (N * (W * Wᵀ) * N) * W) := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        simp only [Matrix.mul_assoc]; norm_num
    _ = Wᵀ * (N - 1 - zeros s * N - N * zeros s) * W := by
        rw [c, Matrix.mul_smul, Matrix.smul_mul, sand, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
        norm_num
    _ = Wᵀ * N * W - Wᵀ * W - Wᵀ * (zeros s * N) * W - Wᵀ * (N * zeros s * W) := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
    _ = _ := by
        rw [a, b, h.iso, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, h.iso,
          Matrix.mul_assoc]
        module

lemma ones_card (s : Q → Bool) : (ones s : ℝ) = #{i | s i = true} := by
  simp only [ones, bit, sum_boole]

lemma Half.inv_trace (h : Half M W) {s : Q → Bool} (h0 : pdet M s ≠ 0) :
    (involution M W s).trace = 2 * ((ones s : ℝ) - M.trace) := by
  have a := trace_defect h0
  rw [h.defect, Matrix.mul_smul, trace_smul, ← ones_card] at a
  rw [involution, trace_smul, trace_mul_comm, ← Matrix.mul_assoc, trace_mul_comm]
  simp only [smul_eq_mul] at a ⊢
  linarith

lemma Half.contr (h : Half M W) : Contr M := by
  have d : (M - M * M).PosSemidef := by
    rw [h.defect]
    have := (posSemidef_self_mul_conjTranspose W).smul (by norm_num : (0:ℝ) ≤ 1 / 4)
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have s : Mᴴ = M := by rw [conjTranspose_eq_transpose_of_trivial, h.symm]
  constructor
  · have := d.add (posSemidef_conjTranspose_mul_self M)
    rwa [s, sub_add_cancel] at this
  · have := d.add (posSemidef_conjTranspose_mul_self (1 - M))
    rw [conjTranspose_sub, conjTranspose_one, s] at this
    convert this using 1
    noncomm_ring

lemma Half.pdet_nonneg (h : Half M W) (s : Q → Bool) : 0 ≤ pdet M s := h.contr.mass_nonneg s

/-- The first three moments of the trace. -/
lemma Half.moments (h : Half M W) : ∑ s, pdet M s * (2 * ((ones s : ℝ) - M.trace)) = 0 ∧
    ∑ s, pdet M s * (2 * ((ones s : ℝ) - M.trace)) ^ 2 = (Fintype.card ι : ℝ) ∧
    ∑ s, pdet M s * (2 * ((ones s : ℝ) - M.trace)) ^ 3 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have e (s : Q → Bool) : pdet M s * (2 * ((ones s : ℝ) - M.trace)) =
      2 * (pdet M s * ones s) - 2 * M.trace * pdet M s := by ring
    simp only [e, sum_sub_distrib, ← mul_sum, count_one, pdet_sum]
    ring
  · have e (s : Q → Bool) : pdet M s * (2 * ((ones s : ℝ) - M.trace)) ^ 2 =
      4 * (pdet M s * ((ones s : ℝ) - M.trace) ^ 2) := by ring
    simp only [e, ← mul_sum, variance]
    rw [← trace_sub, h.defect, trace_smul, trace_mul_comm, h.iso, trace_one, smul_eq_mul]
    ring
  · have e (s : Q → Bool) : pdet M s * (2 * ((ones s : ℝ) - M.trace)) ^ 3 =
      8 * (pdet M s * ((ones s : ℝ) - M.trace) ^ 3) := by ring
    simp only [e, ← mul_sum, third]
    have a : (M - M * M) * (1 - (2:ℝ) • M) = 0 := by
      have : Wᵀ * M = (1 / 2 : ℝ) • Wᵀ := by
        have := congrArg transpose h.half
        rwa [transpose_mul, h.symm, transpose_smul] at this
      rw [h.defect, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul,
        Matrix.mul_assoc, this, Matrix.mul_smul, smul_smul]
      norm_num
    have b := congrArg trace a
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_one,
      Matrix.mul_smul, Matrix.mul_smul, trace_sub, trace_sub, trace_sub, trace_smul, trace_smul,
      trace_zero, smul_eq_mul, smul_eq_mul] at b
    linarith

/-! ## Rotations -/

abbrev O (Q : Type*) [Fintype Q] [DecidableEq Q] := unitary (Matrix Q Q ℝ)

lemma left_inv' (U : O Q) : U.1ᵀ * U.1 = 1 := by
  have := Unitary.star_mul_self_of_mem U.2
  rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this

lemma right_inv' (U : O Q) : U.1 * U.1ᵀ = 1 := by
  have := Unitary.mul_star_self_of_mem U.2
  rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this

lemma cancel_right {κ : Type*} (U : O Q) (X : Matrix Q κ ℝ) : U.1 * (U.1ᵀ * X) = X := by
  rw [← Matrix.mul_assoc, right_inv', Matrix.one_mul]

def rot (M : Matrix Q Q ℝ) (U : O Q) : Matrix Q Q ℝ := U.1ᵀ * M * U.1

lemma Half.turn (h : Half M W) (U : O Q) : Half (rot M U) (U.1ᵀ * W) := by
  constructor
  · simp only [rot, transpose_mul, transpose_transpose, h.symm, Matrix.mul_assoc]
  · rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, cancel_right, h.iso]
  · rw [rot, Matrix.mul_assoc, Matrix.mul_assoc, cancel_right, h.half, Matrix.mul_smul]
  · have : rot M U - rot M U * rot M U = U.1ᵀ * (M - M * M) * U.1 := by
      simp only [rot, Matrix.mul_assoc, cancel_right, Matrix.mul_sub, Matrix.sub_mul]
    rw [this, h.defect]
    simp only [Matrix.mul_smul, Matrix.smul_mul, transpose_mul, transpose_transpose,
      Matrix.mul_assoc]

/-- A reflection that exchanges two vectors of the same length. -/
lemma reflect {y z : ι → ℝ} (h : y ⬝ᵥ y = z ⬝ᵥ z) :
    ∃ S : Matrix ι ι ℝ, Sᵀ = S ∧ S * S = 1 ∧ S *ᵥ y = z := by
  rcases eq_or_ne y z with rfl | hne
  · exact ⟨1, transpose_one, Matrix.one_mul 1, one_mulVec y⟩
  · set w := y - z with hw
    have w0 : w ⬝ᵥ w ≠ 0 := by
      rw [Ne, dotProduct_self_eq_zero]; exact sub_ne_zero.mpr hne
    have e : w ⬝ᵥ w = 2 * (w ⬝ᵥ y) := by
      simp only [hw, sub_dotProduct, dotProduct_sub, dotProduct_comm z y, h]; ring
    refine ⟨1 - (2 / (w ⬝ᵥ w)) • vecMulVec w w, ?_, ?_, ?_⟩
    · rw [transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec]
    · have : vecMulVec w w * vecMulVec w w = (w ⬝ᵥ w) • vecMulVec w w := by
        rw [vecMulVec_mul_vecMulVec, vecMulVec_smul]
      generalize vecMulVec w w = V at this
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_sub,
        Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, this, smul_smul, smul_smul]
      have : 2 / (w ⬝ᵥ w) * (2 / (w ⬝ᵥ w) * (w ⬝ᵥ w)) = 2 * (2 / (w ⬝ᵥ w)) := by
        field_simp
      rw [mul_assoc, this, mul_smul]
      module
    · rw [Matrix.sub_mulVec, one_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec]
      have : (2 / (w ⬝ᵥ w)) • MulOpposite.op (w ⬝ᵥ y) • w = w := by
        ext i
        simp only [Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul]
        field_simp
        rw [e]; ring
      rw [this, hw]; abel

/-- The reflection of the range of W as a rotation that commutes with M. -/
lemma Half.lift (h : Half M W) {S : Matrix ι ι ℝ} (hS : Sᵀ = S) (hS2 : S * S = 1) :
    ∃ R : O Q, rot M R = M ∧ R.1ᵀ * W = W * S := by
  let R : Matrix Q Q ℝ := 1 + W * (S - 1) * Wᵀ
  have iso (X : Matrix ι Q ℝ) : Wᵀ * (W * X) = X := by rw [← Matrix.mul_assoc, h.iso, Matrix.one_mul]
  have Rs : Rᵀ = R := by
    simp only [R, transpose_add, transpose_one, transpose_mul, transpose_transpose, transpose_sub,
      hS, Matrix.mul_assoc]
  have RR : R * R = 1 := by
    have : W * (S - 1) * Wᵀ * (W * (S - 1) * Wᵀ) = W * ((S - 1) * (S - 1)) * Wᵀ := by
      simp only [Matrix.mul_assoc, iso]
    have q : (S - 1) * (S - 1) = -(2 : ℝ) • (S - 1) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, hS2]; simp only [Matrix.mul_one, Matrix.one_mul]; module
    simp only [R]
    rw [q, Matrix.mul_smul, Matrix.smul_mul] at this
    generalize W * (S - 1) * Wᵀ = Y at *
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, this]
    module
  have RW : R * W = W * S := by
    simp only [R, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, h.iso, Matrix.mul_one,
      Matrix.mul_sub]
    abel
  have Wt : Wᵀ * M = (1 / 2 : ℝ) • Wᵀ := by
    have := congrArg transpose h.half
    rwa [transpose_mul, h.symm, transpose_smul] at this
  have com : M * R = R * M := by
    simp only [R, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul]
    congr 1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h.half, Matrix.mul_assoc _ Wᵀ M, Wt]
    simp only [Matrix.smul_mul, Matrix.mul_smul]
  have mem : R ∈ unitary (Matrix Q Q ℝ) := by
    rw [Unitary.mem_iff, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, Rs]
    exact ⟨RR, RR⟩
  refine ⟨⟨R, mem⟩, ?_, ?_⟩
  · change Rᵀ * M * R = M
    rw [Matrix.mul_assoc, com, ← Matrix.mul_assoc, Rs, RR, Matrix.one_mul]
  · change Rᵀ * W = _
    rw [Rs, RW]

end Bandwidth
