-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import Bandwidth.Pattern

/-! # The kernel after reading a layer

It stays between 0 and 1, and a projection stays a projection. Both follow from identities for a
whole layer. `Contr.mass_nonneg` adapts `Past/Process.lean` (commit 4694fc02) to ℝ and ℂ. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Bandwidth
open Finset Matrix
open scoped ComplexOrder

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

section field
variable {F : Type*} [Field F]

omit [Fintype ι] in
lemma zeros_compl (s : ι → Bool) : (zeros (fun i => !s i) : Matrix ι ι F) = 1 - zeros s := by
  rw [zeros, zeros, ← diagonal_one, diagonal_sub]
  congr 1; ext i; cases h : s i <;> simp

lemma core_mul {A : Matrix ι ι F} {s : ι → Bool} (h : pdet A s ≠ 0) :
    A * (A - zeros s)⁻¹ = 1 + zeros s * (A - zeros s)⁻¹ := by
  have := Matrix.mul_nonsing_inv _ (core_unit h)
  rw [Matrix.sub_mul] at this
  exact sub_eq_iff_eq_add.mp this

lemma mul_core {A : Matrix ι ι F} {s : ι → Bool} (h : pdet A s ≠ 0) :
    (A - zeros s)⁻¹ * A = 1 + (A - zeros s)⁻¹ * zeros s := by
  have := Matrix.nonsing_inv_mul _ (core_unit h)
  rw [Matrix.mul_sub] at this
  exact sub_eq_iff_eq_add.mp this

lemma inv_neg' (M : Matrix ι ι F) : (-M)⁻¹ = -M⁻¹ := by
  by_cases hu : IsUnit M.det
  · exact inv_eq_left_inv (by rw [neg_mul_neg, nonsing_inv_mul _ hu])
  · have : ¬IsUnit (-M).det := by
      rw [det_neg]; intro q; exact hu (isUnit_of_mul_isUnit_right q)
    rw [nonsing_inv_apply_not_isUnit _ hu, nonsing_inv_apply_not_isUnit _ this, neg_zero]

lemma compl_blocks (K : Matrix (ι ⊕ κ) (ι ⊕ κ) F) :
    (1 - K).toBlocks₁₁ = 1 - K.toBlocks₁₁ ∧ (1 - K).toBlocks₁₂ = -K.toBlocks₁₂ ∧
      (1 - K).toBlocks₂₁ = -K.toBlocks₂₁ ∧ (1 - K).toBlocks₂₂ = 1 - K.toBlocks₂₂ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;>
    simp [toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂, Matrix.one_apply]

lemma core_compl (A : Matrix ι ι F) (s : ι → Bool) :
    (1 - A - zeros (fun i => !s i))⁻¹ = -(A - zeros s)⁻¹ := by
  rw [← inv_neg', zeros_compl]
  congr 1; abel

/-- Exchanging ones and zeros exchanges the kernel and its complement. -/
lemma schur_compl (K : Matrix (ι ⊕ κ) (ι ⊕ κ) F) (s : ι → Bool) :
    schur (1 - K) (fun i => !s i) = 1 - schur K s := by
  obtain ⟨a, b, c, d⟩ := compl_blocks K
  rw [schur, schur, a, b, c, d, core_compl]
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  abel

lemma blocks_sq {K : Matrix (ι ⊕ κ) (ι ⊕ κ) F} (hK : K * K = K) :
    K.toBlocks₁₁ * K.toBlocks₁₁ + K.toBlocks₁₂ * K.toBlocks₂₁ = K.toBlocks₁₁ ∧
    K.toBlocks₁₁ * K.toBlocks₁₂ + K.toBlocks₁₂ * K.toBlocks₂₂ = K.toBlocks₁₂ ∧
    K.toBlocks₂₁ * K.toBlocks₁₁ + K.toBlocks₂₂ * K.toBlocks₂₁ = K.toBlocks₂₁ ∧
    K.toBlocks₂₁ * K.toBlocks₁₂ + K.toBlocks₂₂ * K.toBlocks₂₂ = K.toBlocks₂₂ := by
  have := hK
  rw [← fromBlocks_toBlocks K, fromBlocks_multiply, fromBlocks_inj] at this
  exact this

/-- N (A - A²) in terms of N, where N = (A - Z)⁻¹. -/
lemma core_defect {A : Matrix ι ι F} {s : ι → Bool} (h : pdet A s ≠ 0) :
    (A - zeros s)⁻¹ * (A - A * A) = 1 - (A - zeros s) - zeros s -
      (A - zeros s)⁻¹ * zeros s * (A - zeros s) := by
  have a := mul_core h
  calc (A - zeros s)⁻¹ * (A - A * A) = (A - zeros s)⁻¹ * A * (1 - A) := by noncomm_ring
    _ = _ := by
      rw [a]
      have z := zeros_sq (R := F) s
      have : (A - zeros s)⁻¹ * zeros s * (A - zeros s) =
        (A - zeros s)⁻¹ * zeros s * A - (A - zeros s)⁻¹ * zeros s := by
        rw [Matrix.mul_sub, Matrix.mul_assoc _ (zeros s) (zeros s), z]
      rw [this]
      noncomm_ring

/-- N (A - A²) N in terms of N. -/
lemma core_sandwich {A : Matrix ι ι F} {s : ι → Bool} (h : pdet A s ≠ 0) :
    (A - zeros s)⁻¹ * (A - A * A) * (A - zeros s)⁻¹ = (A - zeros s)⁻¹ - 1 -
      zeros s * (A - zeros s)⁻¹ - (A - zeros s)⁻¹ * zeros s := by
  rw [core_defect h]
  have a := Matrix.mul_nonsing_inv _ (core_unit h)
  simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc _ _ (A - zeros s)⁻¹] at a ⊢
  rw [a, Matrix.mul_one]

/-- After any word a projection remains a projection. -/
theorem schur_proj {K : Matrix (ι ⊕ κ) (ι ⊕ κ) F} (hK : K * K = K) {s : ι → Bool}
    (h : pdet K.toBlocks₁₁ s ≠ 0) : schur K s * schur K s = schur K s := by
  obtain ⟨k11, k12, k21, k22⟩ := blocks_sq hK
  have sand := core_sandwich h
  have l := core_mul h
  have r := mul_core h
  unfold schur
  set A := K.toBlocks₁₁
  set B := K.toBlocks₁₂
  set C := K.toBlocks₂₁
  set D := K.toBlocks₂₂
  set N := (A - zeros s)⁻¹
  have e1 : B * C = A - A * A := eq_sub_of_add_eq' k11
  have e2 : B * D = B - A * B := eq_sub_of_add_eq' k12
  have e3 : D * C = C - C * A := eq_sub_of_add_eq' k21
  have e4 : D * D = D - C * B := eq_sub_of_add_eq' k22
  have x1 : D * (C * N * B) = C * N * B - C * B - C * (zeros s * N) * B := by
    calc _ = D * C * N * B := by simp only [Matrix.mul_assoc]
      _ = C * N * B - C * (A * N) * B := by rw [e3]; simp only [Matrix.sub_mul, Matrix.mul_assoc]
      _ = _ := by
        rw [l, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]; abel
  have x2 : C * N * B * D = C * N * B - C * B - C * (N * zeros s) * B := by
    calc _ = C * N * (B * D) := by simp only [Matrix.mul_assoc]
      _ = C * N * B - C * (N * A) * B := by rw [e2]; simp only [Matrix.mul_sub, Matrix.mul_assoc]
      _ = _ := by
        rw [r, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]; abel
  have x3 : C * N * B * (C * N * B) = C * N * B - C * B - C * (zeros s * N) * B -
      C * (N * zeros s) * B := by
    calc _ = C * (N * (B * C) * N) * B := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [e1, sand]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, e4, x1, x2, x3]
  abel

lemma trace_zeros (s : ι → Bool) :
    (zeros s : Matrix ι ι F).trace = Fintype.card ι - #{i | s i = true} := by
  have : ∀ i, (if s i then (0:F) else 1) = 1 - if s i then 1 else 0 := by
    intro i; cases s i <;> simp
  simp [zeros, trace_diagonal, this, sum_boole]

/-- The trace of N (A - A²). -/
lemma trace_defect {A : Matrix ι ι F} {s : ι → Bool} (h : pdet A s ≠ 0) :
    ((A - zeros s)⁻¹ * (A - A * A)).trace = (#{i | s i = true} : F) - A.trace := by
  have : ((A - zeros s)⁻¹ * zeros s * (A - zeros s)).trace = (zeros s : Matrix ι ι F).trace := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (core_unit h), Matrix.one_mul]
  rw [core_defect h, trace_sub, trace_sub, trace_sub, this, trace_sub, trace_zeros, trace_one]
  ring

end field

section contraction
variable {𝕜 : Type*} [RCLike 𝕜]

/-- K and 1 - K are positive semidefinite. -/
structure Contr (K : Matrix ι ι 𝕜) : Prop where
  pos : K.PosSemidef
  co : (1 - K).PosSemidef

lemma Contr.compl {K : Matrix ι ι 𝕜} (h : Contr K) : Contr (1 - K) :=
  ⟨h.co, by rw [sub_sub_cancel]; exact h.pos⟩

lemma Contr.sub {K : Matrix ι ι 𝕜} (h : Contr K) {e : κ → ι} (he : Function.Injective e) :
    Contr (K.submatrix e e) := by
  refine ⟨h.pos.submatrix e, ?_⟩
  have := h.co.submatrix e
  rwa [submatrix_sub, Pi.sub_apply, Pi.sub_apply, submatrix_one _ he] at this

lemma blocks_herm {K : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝕜} (h : K.IsHermitian) :
    K.toBlocks₁₁ᴴ = K.toBlocks₁₁ ∧ K.toBlocks₁₂ᴴ = K.toBlocks₂₁ ∧ K.toBlocks₂₁ᴴ = K.toBlocks₁₂ ∧
      K.toBlocks₂₂ᴴ = K.toBlocks₂₂ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> exact h.apply _ _

/-- The Schur complement as a sum of two congruences. -/
lemma schur_eq {K : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝕜} (hK : K.IsHermitian) {s : ι → Bool}
    (h : pdet K.toBlocks₁₁ s ≠ 0) :
    ∃ (S : Matrix (ι ⊕ κ) κ 𝕜) (T : Matrix ι κ 𝕜),
      schur K s = Sᴴ * K * S + Tᴴ * (1 - K.toBlocks₁₁) * T := by
  obtain ⟨h11, h12, h21, -⟩ := blocks_herm hK
  let P : Matrix ι ι 𝕜 := zeros s
  have z : P * P = P := zeros_sq s
  have zh : Pᴴ = P := zeros_herm s
  let X := (K.toBlocks₁₁ - P)⁻¹ * K.toBlocks₁₂
  have b : K.toBlocks₁₂ = (K.toBlocks₁₁ - P) * X := by
    simp only [X]
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (core_unit h), Matrix.one_mul]
  have c : K.toBlocks₂₁ = Xᴴ * (K.toBlocks₁₁ - P) := by
    rw [← h12, b, conjTranspose_mul, conjTranspose_sub, h11, zh]
  have e : schur K s = K.toBlocks₂₂ - Xᴴ * (K.toBlocks₁₁ - P) * X := by
    rw [schur, Matrix.mul_assoc, ← c]
  refine ⟨fromRows (-((1 - P) * X)) 1, P * X, ?_⟩
  have k : (fromRows (-((1 - P) * X)) (1 : Matrix κ κ 𝕜))ᴴ * K =
      (fromRows (-((1 - P) * X)) (1 : Matrix κ κ 𝕜))ᴴ *
        fromBlocks K.toBlocks₁₁ K.toBlocks₁₂ K.toBlocks₂₁ K.toBlocks₂₂ := by
    rw [fromBlocks_toBlocks]
  rw [e, k]
  clear_value X
  generalize K.toBlocks₁₁ = A at *
  generalize K.toBlocks₁₂ = B at *
  generalize K.toBlocks₂₁ = C at *
  generalize K.toBlocks₂₂ = D at *
  clear_value P
  subst b c
  rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromBlocks,
    fromCols_mul_fromRows]
  simp only [conjTranspose_neg, conjTranspose_mul, conjTranspose_sub, conjTranspose_one, zh,
    Matrix.mul_one, Matrix.one_mul]
  have t2 (Y : Matrix ι κ 𝕜) : P * (P * Y) = P * Y := by rw [← Matrix.mul_assoc, z]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_assoc, t2, Matrix.add_mul]
  abel

/-- Reading a layer preserves positivity. Only the layer itself has to satisfy K ≤ 1. -/
theorem schur_pos {K : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝕜} (hK : K.PosSemidef)
    (h1 : (1 - K.toBlocks₁₁).PosSemidef) {s : ι → Bool} (h : pdet K.toBlocks₁₁ s ≠ 0) :
    (schur K s).PosSemidef := by
  obtain ⟨S, T, e⟩ := schur_eq hK.isHermitian h
  rw [e]
  exact (hK.conjTranspose_mul_mul_same _).add (h1.conjTranspose_mul_mul_same _)

lemma Contr.layer {K : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝕜} (h : Contr K) : Contr K.toBlocks₁₁ :=
  h.sub Sum.inl_injective

theorem Contr.schur {K : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝕜} (h : Contr K) {s : ι → Bool}
    (h0 : pdet K.toBlocks₁₁ s ≠ 0) : Contr (schur K s) := by
  refine ⟨schur_pos h.pos h.layer.co h0, ?_⟩
  rw [← schur_compl]
  have e := (compl_blocks K).1
  refine schur_pos h.co ?_ ?_
  · rw [e]; exact h.layer.compl.co
  · rw [e, pdet_compl]; exact h0

/-- The probability of the word x under the kernel K. -/
def mass (K : Matrix ι ι 𝕜) (x : ι → Bool) : ℝ := RCLike.re (pdet K x)

lemma mass_sum (K : Matrix ι ι 𝕜) : ∑ x, mass K x = 1 := by
  have := congrArg RCLike.re (pdet_sum K)
  simpa [mass] using this

lemma herm_det {M : Matrix ι ι 𝕜} (h : M.IsHermitian) : (RCLike.re M.det : 𝕜) = M.det := by
  have := congrArg det h.eq
  rw [det_conjTranspose] at this
  exact RCLike.conj_eq_iff_re.mp this

lemma mass_det {K : Matrix ι ι 𝕜} (h : K.IsHermitian) (x : ι → Bool) :
    (mass K x : 𝕜) = pdet K x := by
  have a : (∏ i, sgn (x i) : 𝕜) = ((∏ i, sgn (x i) : ℝ) : 𝕜) := by
    rw [RCLike.ofReal_prod]
    refine prod_congr rfl fun i _ => ?_
    cases x i <;> simp [sgn]
  have b : (K - zeros x).IsHermitian := h.sub (zeros_herm x)
  rw [mass, pdet_eq, a, ← herm_det b, ← RCLike.ofReal_mul, RCLike.ofReal_re]

/-- A pattern matrix of a strict contraction is invertible. -/
lemma pattern_ne {M : Matrix ι ι 𝕜} (hp : M.PosDef) (hq : (1 - M).PosDef) (x : ι → Bool) :
    pdet M x ≠ 0 := by
  intro h0
  obtain ⟨v, hv, e⟩ := exists_mulVec_eq_zero_iff.mpr h0
  have hM := hp.isHermitian.eq
  have prod : (M * (1 - M)).PosDef := by
    have e : M * (1 - M) = Mᴴ * (1 - M) * M + (1 - M)ᴴ * M * (1 - M) := by
      rw [hM, hq.isHermitian.eq]; noncomm_ring
    rw [e]
    exact (hq.conjTranspose_mul_mul_same hp.mulVec_injective).add
      (hp.conjTranspose_mul_mul_same hq.mulVec_injective)
  have s := prod.dotProduct_mulVec_pos hv
  have z : star v ⬝ᵥ (M * (1 - M)) *ᵥ v = 0 := by
    rw [← mulVec_mulVec, ← hM, dotProduct_mulVec, ← star_mulVec]
    refine sum_eq_zero fun i _ => ?_
    have c := congrFun e i
    have r : (pattern M x *ᵥ v) i = if x i then (M *ᵥ v) i else ((1 - M) *ᵥ v) i := by
      cases hx : x i <;> simp [pattern, mulVec, row, hx]
    rw [r] at c
    rw [Pi.star_apply, hM]
    cases hx : x i
    · rw [hx] at c
      have c : ((1 - M) *ᵥ v) i = 0 := by simpa using c
      rw [c, mul_zero]
    · rw [hx] at c
      have c : (M *ᵥ v) i = 0 := by simpa using c
      rw [c, star_zero, zero_mul]
  exact s.ne' z

/-- Word masses of a positive contraction are nonnegative. On the segment from 1/2 to K they do not
    vanish before the endpoint. -/
theorem Contr.mass_nonneg {K : Matrix ι ι 𝕜} (h : Contr K) (x : ι → Bool) : 0 ≤ mass K x := by
  by_contra neg
  have neg : mass K x < 0 := not_le.mp neg
  let J (t : ℝ) : Matrix ι ι 𝕜 := ((1 - t) / 2) • 1 + t • K
  have hJ : Continuous fun t => mass (J t) x := by
    refine RCLike.continuous_re.comp (Continuous.matrix_det (continuous_matrix fun i j => ?_))
    have c : Continuous fun t : ℝ => ((1 - t) / 2) • (1 : Matrix ι ι 𝕜) i j + t • K i j := by
      fun_prop
    cases hx : x i
    · refine (continuous_const (y := (1 : Matrix ι ι 𝕜) i j).sub c).congr fun t => ?_
      simp [pattern, row, hx, J]
    · refine c.congr fun t => ?_
      simp [pattern, row, hx, J]
  have j1 : J 1 = K := by simp [J]
  have j0 : 0 < mass (J 0) x := by
    have : pattern (J 0) x = (1/2 : ℝ) • 1 := by
      ext i j
      cases hx : x i <;> simp [pattern, row, hx, J, Matrix.one_apply]
      split_ifs
      · rw [RCLike.real_smul_eq_coe_mul]; push_cast; ring
      · simp
    rw [mass, pdet, this, det_smul_of_tower, det_one]
    simp only [RCLike.smul_re, RCLike.one_re, mul_one]
    positivity
  have mem : (0:ℝ) ∈ Set.Icc (mass (J 1) x) (mass (J 0) x) := ⟨by rw [j1]; exact neg.le, j0.le⟩
  obtain ⟨t, ht, z⟩ := intermediate_value_Icc' zero_le_one hJ.continuousOn mem
  have t1 : t < 1 := ht.2.lt_of_ne fun q => by
    subst q
    simp only [j1] at z
    exact neg.ne z
  have half : 0 < (1 - t) / 2 := by linarith
  have p1 : (J t).PosDef := (PosDef.one.smul half).add_posSemidef (h.pos.smul ht.1)
  have p2 : (1 - J t).PosDef := by
    have : 1 - J t = ((1 - t) / 2) • 1 + t • (1 - K) := by simp only [J]; module
    rw [this]
    exact (PosDef.one.smul half).add_posSemidef (h.co.smul ht.1)
  refine pattern_ne p1 p2 x ?_
  rw [← mass_det p1.isHermitian, show mass (J t) x = 0 from z, RCLike.ofReal_zero]

end contraction
end Bandwidth
