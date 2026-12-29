-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import Bandwidth.Hide

/-! # One rotation for all histories

The posterior variance after a layer against its average over the rotation, display (14), and the
choice of a single rotation for a finite family of states. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Bandwidth
open Finset Matrix MeasureTheory
open scoped ComplexOrder

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- The expected variance of the target after the rotated layer is read. -/
def after (P : Matrix (I ⊕ Unit) (I ⊕ Unit) ℝ) (U : O (I ⊕ J)) : ℝ :=
  ∑ s, pdet (small P U).toBlocks₁₁ s * var (schur (small P U) s)

lemma inner_eq (P : Matrix (I ⊕ Unit) (I ⊕ Unit) ℝ) : (inner P : Matrix (I ⊕ J) (I ⊕ J) ℝ) =
    mid P + (1 / 2 - P (Sum.inr ()) (Sum.inr ())) •
      vecMulVec (Sum.elim (dir P) 0) (Sum.elim (dir P) 0) := by
  ext (i | i) (j | j)
  · simp only [inner, mid, Matrix.add_apply, Matrix.smul_apply, fromBlocks_apply₁₁, vecMulVec_apply,
      Sum.elim_inl, smul_eq_mul]
    ring
  all_goals simp [inner, mid, vecMulVec_apply]

lemma rot_add (A : Matrix I I ℝ) (c : ℝ) (y : I → ℝ) (U : O I) :
    rot (A + c • vecMulVec y y) U = rot A U + c • vecMulVec (U.1ᵀ *ᵥ y) (U.1ᵀ *ᵥ y) := by
  rw [rot, rot, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec,
    vecMulVec_mul, ← mulVec_transpose]

section step
variable {P : Matrix (I ⊕ Unit) (I ⊕ Unit) ℝ} (hP : Proj P) (h0 : 0 < var P)
include hP h0

lemma mean_mem : 0 < P (Sum.inr ()) (Sum.inr ()) ∧ P (Sum.inr ()) (Sum.inr ()) < 1 := by
  have : 0 < P (Sum.inr ()) (Sum.inr ()) * (1 - P (Sum.inr ()) (Sum.inr ())) := h0
  constructor <;> nlinarith

/-- The lower bound (1 - d²)(1 - βd) for a fixed rotation and word. -/
lemma step_word (U : O (I ⊕ J)) (s : I ⊕ J → Bool) :
    var P * (pdet (rot (mid P) U) s * ((1 - dev (mid P) (wid P) U s (e (Sum.inl ())) ^ 2) *
      (1 - (1 - 2 * P (Sum.inr ()) (Sum.inr ())) * dev (mid P) (wid P) U s (e (Sum.inl ()))))) ≤
    pdet (small P U).toBlocks₁₁ s * var (schur (small P U) s) := by
  have hH := (half_mid hP h0 (J := J)).turn U
  have hS := small_proj hP U
  obtain ⟨p0, p1⟩ := mean_mem hP h0
  have r0 : 0 ≤ pdet (small P U).toBlocks₁₁ s * var (schur (small P U) s) := by
    by_cases h : pdet (small P U).toBlocks₁₁ s = 0
    · rw [h, zero_mul]
    · exact mul_nonneg (hS.contr.layer.mass_nonneg s) (hS.schur h).var_nonneg
  have q0 := hH.pdet_nonneg s
  rcases q0.eq_or_lt with q0 | q0
  · rw [← q0, zero_mul, mul_zero]; exact r0
  set p := P (Sum.inr ()) (Sum.inr ()) with hp
  set M := rot (mid P : Matrix (I ⊕ J) (I ⊕ J) ℝ) U with hM
  set q := pdet M s with hq
  set z := U.1ᵀ *ᵥ (Sum.elim (dir P) 0 : I ⊕ J → ℝ) with hz
  set d := dev (mid P) (wid P) U s (e (Sum.inl ())) with hd
  have d1 : |d| ≤ 1 := by
    have := (half_mid hP h0 (J := J)).dev_le U q0.ne' (e (Sum.inl ()))
    simpa using this
  have zN : z ⬝ᵥ (M - zeros s)⁻¹ *ᵥ z = 2 * d := by
    have w : (fun i => (U.1ᵀ * (wid P : Matrix (I ⊕ J) (Unit ⊕ J) ℝ)) i (Sum.inl ())) = z := by
      ext i
      rw [Matrix.mul_apply, hz, mulVec, dotProduct]
      refine sum_congr rfl fun j _ => ?_
      rcases j with j | j <;> simp [wid]
    rw [hd, dev, quad_one, involution, Matrix.smul_apply, ← hM, smul_eq_mul]
    have : ((U.1ᵀ * (wid P : Matrix (I ⊕ J) (Unit ⊕ J) ℝ))ᵀ * (M - zeros s)⁻¹ *
        (U.1ᵀ * (wid P : Matrix (I ⊕ J) (Unit ⊕ J) ℝ)) : Matrix (Unit ⊕ J) (Unit ⊕ J) ℝ)
          (Sum.inl ()) (Sum.inl ()) =
        z ⬝ᵥ (M - zeros s)⁻¹ *ᵥ z := by
      rw [← w, dotProduct_mulVec, Matrix.mul_apply, dotProduct]
      refine sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_apply]
      rfl
    rw [this]; ring
  set A := (small P U).toBlocks₁₁ with hA
  have eA : A = M + (1 / 2 - p) • vecMulVec z z := by
    rw [hA, small_layer, inner_eq, rot_add]
  have rk (c : ℝ) : pdet (M + c • vecMulVec z z) s = q * (1 + c * (2 * d)) := by
    rw [← smul_vecMulVec, pdet_rank_one _ _ _ q0.ne', mulVec_smul, dotProduct_smul, zN, smul_eq_mul]
  have PA : pdet A s = q * (1 + (1 - 2 * p) * d) := by rw [eA, rk]; ring
  have bd : |(1 - 2 * p) * d| < 1 := by
    rw [abs_mul]
    have : |1 - 2 * p| < 1 := by rw [abs_lt]; constructor <;> linarith
    calc _ ≤ |1 - 2 * p| * 1 := mul_le_mul_of_nonneg_left d1 (abs_nonneg _)
      _ < 1 := by rwa [mul_one]
  have pos : 0 < 1 + (1 - 2 * p) * d := by linarith [(abs_lt.mp bd).1]
  have PA0 : 0 < pdet A s := by rw [PA]; exact mul_pos q0 pos
  have tq : pdet A s * schur (small P U) s (Sum.inr ()) (Sum.inr ()) = p * q * (1 - d) := by
    have col : (fun i => small P U (Sum.inl i) (Sum.inr (Sum.inr ()))) = √(var P) • z := by
      rw [small_col, dir_col hP h0, hz, ← mulVec_smul]
      congr 1
      ext (i | i) <;> simp
    have row : (fun i => small P U (Sum.inr (Sum.inr ())) (Sum.inl i)) = √(var P) • z := by
      rw [← col]
      ext i
      exact congrFun (congrFun hS.symm (Sum.inl i)) (Sum.inr (Sum.inr ()))
    have t : schur (small P U) s (Sum.inr ()) (Sum.inr ()) =
        p - var P * (z ⬝ᵥ (A - zeros s)⁻¹ *ᵥ z) := by
      have : ((small P U).toBlocks₂₁ * (A - zeros s)⁻¹ * (small P U).toBlocks₁₂ :
          Matrix (J ⊕ Unit) (J ⊕ Unit) ℝ) (Sum.inr ()) (Sum.inr ()) = (fun i => small P U (Sum.inr (Sum.inr ())) (Sum.inl i)) ⬝ᵥ
            (A - zeros s)⁻¹ *ᵥ fun i => small P U (Sum.inl i) (Sum.inr (Sum.inr ())) := by
        rw [dotProduct_mulVec, Matrix.mul_apply, dotProduct]
        refine sum_congr rfl fun j _ => ?_
        rw [Matrix.mul_apply]
        rfl
      rw [schur, Matrix.sub_apply, ← hA, this, row, col, mulVec_smul, dotProduct_smul,
        smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, Real.mul_self_sqrt h0.le]
      congr 1
      exact small_target P U
    have r1 : pdet (A + (-(1 - p)) • vecMulVec z z) s =
        pdet A s * (1 - (1 - p) * (z ⬝ᵥ (A - zeros s)⁻¹ *ᵥ z)) := by
      rw [← smul_vecMulVec, pdet_rank_one _ _ _ PA0.ne', mulVec_smul, dotProduct_smul, smul_eq_mul]
      ring
    have r2 : A + (-(1 - p)) • vecMulVec z z = M + (-(1 / 2 : ℝ)) • vecMulVec z z := by
      rw [eA]; module
    rw [r2, rk] at r1
    have vp : var P = p * (1 - p) := rfl
    rw [t, vp]
    linear_combination -p * r1
  set t := schur (small P U) s (Sum.inr ()) (Sum.inr ())
  have vt : var (schur (small P U) s) = t * (1 - t) := rfl
  have tq' : pdet A s * (1 - t) = (1 - p) * q * (1 + d) := by
    rw [mul_one_sub, tq, PA]; ring
  have vp : var P = p * (1 - p) := rfl
  rw [vt]
  refine le_of_mul_le_mul_left ?_ PA0
  have e1 : pdet A s * (pdet A s * (t * (1 - t))) = p * (1 - p) * q ^ 2 * (1 - d ^ 2) := by
    calc _ = (pdet A s * t) * (pdet A s * (1 - t)) := by ring
      _ = _ := by rw [tq, tq']; ring
  rw [e1, PA, vp]
  have d2 : 0 ≤ 1 - d ^ 2 := by
    have := (sq_le_one_iff_abs_le_one d).mpr d1
    linarith
  have c0 : 0 ≤ p * (1 - p) * q ^ 2 * (1 - d ^ 2) * ((1 - 2 * p) * d) ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg p0.le (by linarith)) (sq_nonneg _)) d2)
      (sq_nonneg _)
  linarith

end step

/-- A random rotation keeps on average the fraction k/(k+3) of the variance. -/
theorem hide {P : Matrix (I ⊕ Unit) (I ⊕ Unit) ℝ} (hP : Proj P) :
    ∃ G : O (I ⊕ J) → ℝ, Integrable G (haarO (I ⊕ J)) ∧ (∀ U, G U ≤ after P U) ∧
      ∫ U, G U ∂haarO (I ⊕ J) = Fintype.card J / (Fintype.card J + 3) * var P := by
  rcases hP.var_nonneg.eq_or_lt with h0 | h0
  · refine ⟨fun _ => 0, integrable_zero _ _ _, fun U => sum_nonneg fun s _ => ?_, ?_⟩
    · have hS := small_proj hP U
      by_cases h : pdet (small P U).toBlocks₁₁ s = 0
      · rw [h, zero_mul]
      · exact mul_nonneg (hS.contr.layer.mass_nonneg s) (hS.schur h).var_nonneg
    · rw [integral_zero, ← h0, mul_zero]
  · have H := half_mid hP h0 (J := J)
    set β := 1 - 2 * P (Sum.inr ()) (Sum.inr ())
    let q (U : O (I ⊕ J)) (s : I ⊕ J → Bool) := pdet (rot (mid P) U) s
    let d (U : O (I ⊕ J)) (s : I ⊕ J → Bool) := dev (mid P) (wid P) U s (e (Sum.inl ()))
    have int (j : ℕ) : Integrable (fun U => ∑ s, q U s * d U s ^ j) (haarO (I ⊕ J)) :=
      integrable_finsetSum _ fun s _ => H.integrable j s _
    have e1 (U : O (I ⊕ J)) : ∑ s, var P * (q U s * ((1 - d U s ^ 2) * (1 - β * d U s))) =
        var P * ((1 - ∑ s, q U s * d U s ^ 2) - β * ∑ s, q U s * d U s ^ 1 +
          β * ∑ s, q U s * d U s ^ 3) := by
      have one : ∑ s, q U s = 1 := pdet_sum _
      have t (s : I ⊕ J → Bool) : q U s * ((1 - d U s ^ 2) * (1 - β * d U s)) = q U s -
        q U s * d U s ^ 2 - β * (q U s * d U s ^ 1) + β * (q U s * d U s ^ 3) := by ring
      simp only [← mul_sum, t, sum_add_distrib, sum_sub_distrib, one]
    refine ⟨fun U => ∑ s, var P * (q U s * ((1 - d U s ^ 2) * (1 - β * d U s))), ?_,
      fun U => sum_le_sum fun s _ => step_word hP h0 U s, ?_⟩
    · simp only [e1]
      exact ((((integrable_const 1).sub (int 2)).sub ((int 1).const_mul β)).add
        ((int 3).const_mul β)).const_mul _
    · simp only [e1]
      have i1 : Integrable (fun U => 1 - ∑ s, q U s * d U s ^ 2) (haarO (I ⊕ J)) :=
        (integrable_const 1).sub (int 2)
      have i2 : Integrable (fun U => 1 - ∑ s, q U s * d U s ^ 2 - β * ∑ s, q U s * d U s ^ 1)
        (haarO (I ⊕ J)) := i1.sub ((int 1).const_mul β)
      rw [integral_const_mul, integral_add i2 ((int 3).const_mul β),
        integral_sub i1 ((int 1).const_mul β),
        integral_sub (integrable_const 1) (int 2), integral_const_mul, integral_const_mul]
      have m1 : ∫ U, ∑ s, q U s * d U s ^ 1 ∂haarO (I ⊕ J) = 0 := H.mom_one _
      have m2 : ∫ U, ∑ s, q U s * d U s ^ 2 ∂haarO (I ⊕ J) =
        3 / (Fintype.card (Unit ⊕ J) + 2) := H.mom_two _
      have m3 : ∫ U, ∑ s, q U s * d U s ^ 3 ∂haarO (I ⊕ J) = 0 := H.mom_three _
      rw [m1, m2, m3]
      simp only [integral_const, probReal_univ, one_smul, Fintype.card_sum, Fintype.card_unit]
      push_cast
      field_simp
      ring

/-- One rotation serves a whole family of states. -/
theorem one_rotation {A : Type*} [Fintype A] {w : A → ℝ} (hw : ∀ a, 0 ≤ w a)
    {P : A → Matrix (I ⊕ Unit) (I ⊕ Unit) ℝ} (hP : ∀ a, Proj (P a)) :
    ∃ U : O (I ⊕ J), Fintype.card J / (Fintype.card J + 3) * ∑ a, w a * var (P a) ≤
      ∑ a, w a * after (P a) U := by
  choose G hG hle hint using fun a => hide (J := J) (hP a)
  have int : Integrable (fun U => ∑ a, w a * G a U) (haarO (I ⊕ J)) :=
    integrable_finsetSum _ fun a _ => (hG a).const_mul (w a)
  obtain ⟨U, hU⟩ := exists_integral_le int
  refine ⟨U, le_trans (le_of_eq ?_) (hU.trans
    (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hle a U) (hw a)))⟩
  rw [integral_finsetSum _ fun a _ => (hG a).const_mul (w a), mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [integral_const_mul, hint]
  ring

end Bandwidth
