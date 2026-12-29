-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import Bandwidth.OneRotation
import Bandwidth.UpperBound

/-! # The chain of layers on the line

The kernel for t further layers depends on the current state P as A P Aᵀ + L. Sites are numbered by
their distance from the target: t layers of 2k sites, then k terminal sites. The rotations are
chosen from the target outwards, each for all histories at once. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Bandwidth
open Finset Matrix
open scoped ComplexOrder

/-- The part of the kernel that does not depend on the state, with the embedding of the state. -/
structure Ext (k n : ℕ) (A : Matrix (Fin n ⊕ Unit) (Fin k ⊕ Unit) ℝ)
    (L : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ) : Prop where
  iso : Aᵀ * A = 1
  proj : Proj L
  orth : L * A = 0
  oo : A (Sum.inr ()) (Sum.inr ()) = 1
  oi : ∀ j, A (Sum.inr ()) (Sum.inl j) = 0
  io : ∀ i, A (Sum.inl i) (Sum.inr ()) = 0
  far : ∀ (i : Fin n) j, k + k ≤ i → A (Sum.inl i) (Sum.inl j) = 0
  target : ∀ x, L (Sum.inr ()) x = 0
  band : ∀ i j : Fin n, (i : ℕ) + 4 * k ≤ j → L (Sum.inl i) (Sum.inl j) = 0

variable {k n : ℕ} {A : Matrix (Fin n ⊕ Unit) (Fin k ⊕ Unit) ℝ}
  {L : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ}

lemma Ext.zero_row (h : Ext k n A L) {i : Fin n} (hi : k + k ≤ i) (x) : A (Sum.inl i) x = 0 := by
  rcases x with j | j
  · exact h.far i j hi
  · exact h.io i

lemma ext_base (k : ℕ) : Ext k k 1 0 where
  iso := by simp
  proj := ⟨by simp, by simp⟩
  orth := by simp
  oo := by simp
  oi := by simp
  io := by simp
  far i j h := absurd i.2 (by omega)
  target := by simp
  band := by simp

section step
variable (A L) (U : O (Fin k ⊕ Fin k))

/-- The rest of the chain is glued to the partners and the target. -/
def glue : Matrix ((Fin k ⊕ Fin k) ⊕ (Fin n ⊕ Unit)) ((Fin k ⊕ Fin k) ⊕ (Fin k ⊕ Unit)) ℝ :=
  fromBlocks 1 0 0 A

variable (k) in
def rest : Matrix ((Fin k ⊕ Fin k) ⊕ (Fin n ⊕ Unit)) ((Fin k ⊕ Fin k) ⊕ (Fin n ⊕ Unit)) ℝ :=
  fromBlocks 0 0 0 L

def stepA : Matrix ((Fin k ⊕ Fin k) ⊕ (Fin n ⊕ Unit)) (Fin k ⊕ Unit) ℝ := glue A * old U

def stepL : Matrix ((Fin k ⊕ Fin k) ⊕ (Fin n ⊕ Unit)) ((Fin k ⊕ Fin k) ⊕ (Fin n ⊕ Unit)) ℝ :=
  glue A * ((1 / 2 : ℝ) • (fresh U * (fresh U)ᵀ)) * (glue A)ᵀ + rest k L

/-- Positions on the line. -/
def place (k n : ℕ) : (Fin k ⊕ Fin k) ⊕ (Fin n ⊕ Unit) ≃ Fin (k + k + n) ⊕ Unit :=
  (finSumFinEquiv.sumCongr (Equiv.refl _)).trans (first (k + k) n)

lemma place_mid (i : Fin n) : place k n (Sum.inr (Sum.inl i)) = Sum.inl (Fin.natAdd (k + k) i) := rfl
lemma place_target : place k n (Sum.inr (Sum.inr ())) = Sum.inr () := rfl
lemma place_inl (q : Fin k ⊕ Fin k) :
    place k n (Sum.inl q) = Sum.inl (Fin.castAdd n (finSumFinEquiv q)) := rfl

lemma step_kernel (P : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ) :
    stepA A U * P * (stepA A U)ᵀ + stepL A L U = fromBlocks (small P U).toBlocks₁₁
      ((small P U).toBlocks₁₂ * Aᵀ) (A * (small P U).toBlocks₂₁)
      (A * (small P U).toBlocks₂₂ * Aᵀ + L) := by
  have e : stepA A U * P * (stepA A U)ᵀ + stepL A L U =
      glue A * small P U * (glue A)ᵀ + rest k L := by
    rw [stepL, ← add_assoc, small, stepA, transpose_mul, Matrix.mul_add, Matrix.add_mul]
    simp only [Matrix.mul_assoc]
  rw [e]
  conv_lhs => rw [← fromBlocks_toBlocks (small P U)]
  rw [glue, rest, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add]
  simp

lemma step_schur (P : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ) (s : Fin k ⊕ Fin k → Bool) :
    schur (stepA A U * P * (stepA A U)ᵀ + stepL A L U) s =
      A * schur (small P U) s * Aᵀ + L := by
  rw [step_kernel, schur, schur, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
    toBlocks_fromBlocks₂₂, Matrix.mul_sub, Matrix.sub_mul]
  simp only [Matrix.mul_assoc]
  abel

variable {A L}

lemma Ext.step (h : Ext k n A L) : Ext k (k + k + n)
    ((stepA A U).submatrix (place k n).symm id)
    ((stepL A L U).submatrix (place k n).symm (place k n).symm) := by
  have gi : (glue A)ᵀ * glue A = 1 := by
    rw [glue, fromBlocks_transpose, fromBlocks_multiply, h.iso]
    simp
  have gL : (glue A)ᵀ * rest k L = 0 := by
    have : Aᵀ * L = 0 := by
      have := congrArg transpose h.orth
      rwa [transpose_mul, h.proj.symm, transpose_zero] at this
    rw [glue, rest, fromBlocks_transpose, fromBlocks_multiply, this]
    simp
  have pL : Proj (rest k L) :=
    ⟨by rw [rest, fromBlocks_transpose, h.proj.symm]; simp,
      by rw [rest, fromBlocks_multiply, h.proj.idem]; simp⟩
  have Lg : rest k L * glue A = 0 := by
    have := congrArg transpose gL
    rwa [transpose_mul, transpose_transpose, pL.symm, transpose_zero] at this
  have iso : (stepA A U)ᵀ * stepA A U = 1 := by
    rw [stepA, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (glue A), gi, Matrix.one_mul,
      old_iso]
  have proj : Proj (stepL A L U) := (fresh_proj U).extend gi pL Lg
  have orth : stepL A L U * stepA A U = 0 := by
    have : (1 / 2 : ℝ) • (fresh U * (fresh U)ᵀ) * old U = 0 := by
      rw [Matrix.smul_mul, Matrix.mul_assoc, fresh_old, Matrix.mul_zero, smul_zero]
    rw [stepL, stepA, Matrix.add_mul, ← Matrix.mul_assoc (rest k L), Lg, Matrix.zero_mul,
      add_zero, Matrix.mul_assoc _ _ᵀ, ← Matrix.mul_assoc _ᵀ, gi, Matrix.one_mul, Matrix.mul_assoc,
      this, Matrix.mul_zero]
  have eA : stepA A U = fromRows (U.1ᵀ * fromBlocks 1 0 0 0) (A * fromBlocks 0 0 0 1) := by
    rw [stepA, glue, old, fromBlocks_mul_fromRows]
    simp
  have Aq (q : Fin k ⊕ Fin k) : stepA A U (Sum.inl q) (Sum.inr ()) = 0 := by
    rw [eA, fromRows_apply_inl]
    simp [Matrix.mul_apply]
  have Ar (x : Fin n ⊕ Unit) (j : Fin k) : stepA A U (Sum.inr x) (Sum.inl j) = 0 := by
    rw [eA, fromRows_apply_inr]
    simp [Matrix.mul_apply]
  have At (x : Fin n ⊕ Unit) : stepA A U (Sum.inr x) (Sum.inr ()) = A x (Sum.inr ()) := by
    rw [eA, fromRows_apply_inr]
    simp [Matrix.mul_apply]
  have eL : stepL A L U = fromBlocks (small 0 U).toBlocks₁₁
      ((small 0 U).toBlocks₁₂ * Aᵀ) (A * (small 0 U).toBlocks₂₁)
      (A * (small 0 U).toBlocks₂₂ * Aᵀ + L) := by
    rw [← step_kernel, Matrix.mul_zero, Matrix.zero_mul, zero_add]
  have s21 (x) : (small (0 : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ) U).toBlocks₂₁ (Sum.inr ()) x = 0 := by
    rw [small_eq, toBlocks_fromBlocks₂₁]
    simp [Matrix.mul_apply, toBlocks₂₁]
  have s22 (x) : (small (0 : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ) U).toBlocks₂₂ (Sum.inr ()) x = 0 := by
    rw [small_eq, toBlocks_fromBlocks₂₂]
    rcases x with x | x <;> simp [toBlocks₂₂]
  have sp : (place k n).symm (Sum.inr ()) = Sum.inr (Sum.inr ()) := by
    rw [Equiv.symm_apply_eq]; rfl
  have cases (i : Fin (k + k + n)) : (∃ q, (place k n).symm (Sum.inl i) = Sum.inl q ∧ (i : ℕ) < k + k) ∨
      ∃ i' : Fin n, (place k n).symm (Sum.inl i) = Sum.inr (Sum.inl i') ∧ (i : ℕ) = k + k + i' := by
    rcases hx : (place k n).symm (Sum.inl i) with q | i' | u
    · refine Or.inl ⟨q, rfl, ?_⟩
      have := (Equiv.symm_apply_eq _).mp hx
      rw [place_inl, Sum.inl.injEq] at this
      rw [this, Fin.val_castAdd]
      exact (finSumFinEquiv q).2
    · refine Or.inr ⟨i', rfl, ?_⟩
      have := (Equiv.symm_apply_eq _).mp hx
      rw [place_mid, Sum.inl.injEq] at this
      rw [this, Fin.val_natAdd]
    · have := (Equiv.symm_apply_eq _).mp hx
      exact absurd this (by rw [show u = () from rfl, place_target]; simp)
  have dotO (M : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Fin k) ℝ) (y) : (A * M) (Sum.inr ()) y =
      M (Sum.inr ()) y := by
    simp [Matrix.mul_apply, h.oo, h.oi]
  have dotO' (M : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ) (y) : (A * M) (Sum.inr ()) y =
      M (Sum.inr ()) y := by
    simp [Matrix.mul_apply, h.oo, h.oi]
  constructor
  · rw [transpose_submatrix, submatrix_mul_equiv, iso]; simp
  · exact ⟨by rw [transpose_submatrix, proj.symm], by rw [submatrix_mul_equiv, proj.idem]⟩
  · rw [submatrix_mul_equiv, orth]; simp
  · rw [submatrix_apply, sp, id, At, h.oo]
  · intro j; rw [submatrix_apply, sp, id, Ar]
  · intro i
    rw [submatrix_apply, id]
    rcases cases i with ⟨q, hq, -⟩ | ⟨i', hi, -⟩
    · rw [hq, Aq]
    · rw [hi, At, h.io]
  · intro i j hi
    rw [submatrix_apply, id]
    rcases cases i with ⟨q, hq, l⟩ | ⟨i', hi, -⟩
    · omega
    · rw [hi, Ar]
  · intro x
    rw [submatrix_apply, sp, eL]
    rcases (place k n).symm x with q | y
    · rw [fromBlocks_apply₂₁, dotO, s21]
    · rw [fromBlocks_apply₂₂, Matrix.add_apply, h.target, add_zero, Matrix.mul_apply]
      refine sum_eq_zero fun z _ => ?_
      rw [dotO', s22, zero_mul]
  · intro i j hij
    rw [submatrix_apply, eL]
    rcases cases j with ⟨q, hq, l⟩ | ⟨j', hj, l⟩
    · omega
    rcases cases i with ⟨q, hq, l'⟩ | ⟨i', hi, l'⟩
    · rw [hq, hj, fromBlocks_apply₁₂, Matrix.mul_apply]
      refine sum_eq_zero fun z _ => ?_
      rw [transpose_apply, h.zero_row (by omega), mul_zero]
    · rw [hi, hj, fromBlocks_apply₂₂, Matrix.add_apply, h.band i' j' (by omega), add_zero,
        Matrix.mul_apply]
      refine sum_eq_zero fun z _ => ?_
      rw [transpose_apply, h.zero_row (by omega), mul_zero]

end step

end Bandwidth
