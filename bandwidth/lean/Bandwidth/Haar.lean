-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import Bandwidth.Rotation

/-! # Moments under a uniform rotation

`mom M W j y` is the average of (yᵀCy)^j over a uniform rotation and a word of the midpoint law.
For |y| = 1 and h = dim W it is 0, 3/(h+2) and 0 for j = 1, 2, 3, display (13). -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Bandwidth
open Finset Matrix MeasureTheory
open scoped ComplexOrder

variable {Q ι : Type*} [Fintype Q] [DecidableEq Q] [Fintype ι] [DecidableEq ι]

local instance : MeasurableSpace (O Q) := borel _
local instance : BorelSpace (O Q) := ⟨rfl⟩

/-- The uniform distribution on the orthogonal group. -/
def haarO (Q : Type*) [Fintype Q] [DecidableEq Q] : Measure (O Q) := Measure.haarMeasure ⊤

instance : IsProbabilityMeasure (haarO Q) := by
  constructor
  have := Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (O Q)))
  rwa [TopologicalSpace.PositiveCompacts.coe_top] at this

instance : (haarO Q).IsMulLeftInvariant := Measure.isMulLeftInvariant_haarMeasure _

/-- The quadratic form of C after the rotation U and the word s. -/
def dev (M : Matrix Q Q ℝ) (W : Matrix Q ι ℝ) (U : O Q) (s : Q → Bool) (y : ι → ℝ) : ℝ :=
  quad (involution (rot M U) (U.1ᵀ * W) s) y

variable {M : Matrix Q Q ℝ} {W : Matrix Q ι ℝ}

lemma rot_cont (M : Matrix Q Q ℝ) : Continuous fun U : O Q => rot M U := by
  unfold rot
  have : Continuous fun U : O Q => U.1 := continuous_subtypeVal
  exact (this.matrix_transpose.matrix_mul continuous_const).matrix_mul this

lemma pdet_cont (M : Matrix Q Q ℝ) (s : Q → Bool) : Continuous fun U : O Q => pdet (rot M U) s := by
  simp only [pdet_eq]
  exact continuous_const.mul ((rot_cont M).sub continuous_const).matrix_det

lemma dev_meas (M : Matrix Q Q ℝ) (W : Matrix Q ι ℝ) (s : Q → Bool) (y : ι → ℝ) :
    Measurable fun U : O Q => dev M W U s y := by
  have c : Continuous fun U : O Q => rot M U - zeros s := (rot_cont M).sub continuous_const
  have u : Continuous fun U : O Q => U.1 := continuous_subtypeVal
  have v : Continuous fun U : O Q => U.1ᵀ * W := u.matrix_transpose.matrix_mul continuous_const
  have e (U : O Q) : dev M W U s y = (1 / 2 * ((rot M U - zeros s).det)⁻¹) *
      (y ⬝ᵥ ((U.1ᵀ * W)ᵀ * (rot M U - zeros s).adjugate * (U.1ᵀ * W)) *ᵥ y) := by
    rw [dev, quad, involution, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.mul_smul,
      Matrix.smul_mul, smul_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  simp only [e]
  refine (measurable_const.mul c.matrix_det.measurable.inv).mul (Continuous.measurable ?_)
  exact continuous_const.dotProduct
    (((v.matrix_transpose.matrix_mul c.matrix_adjugate).matrix_mul v).matrix_mulVec continuous_const)

/-- |yᵀCy| ≤ |y|² for a symmetric matrix with C² = 1. -/
lemma quad_le {C : Matrix ι ι ℝ} (hC : C.IsSymm) (h1 : C * C = 1) (y : ι → ℝ) :
    |quad C y| ≤ y ⬝ᵥ y := by
  have a : (C *ᵥ y) ⬝ᵥ (C *ᵥ y) = y ⬝ᵥ y := by
    rw [dotProduct_mulVec, vecMul_mulVec, hC.eq, h1, vecMul_one]
  have p : 0 ≤ (y + C *ᵥ y) ⬝ᵥ (y + C *ᵥ y) := sum_nonneg fun i _ => mul_self_nonneg _
  have m : 0 ≤ (y - C *ᵥ y) ⬝ᵥ (y - C *ᵥ y) := sum_nonneg fun i _ => mul_self_nonneg _
  simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub, a,
    dotProduct_comm (C *ᵥ y) y] at p m
  rw [abs_le, quad]
  constructor <;> linarith

lemma Half.dev_le (h : Half M W) (U : O Q) {s : Q → Bool} (h0 : pdet (rot M U) s ≠ 0)
    (y : ι → ℝ) : |dev M W U s y| ≤ y ⬝ᵥ y :=
  quad_le ((h.turn U).inv_symm s) ((h.turn U).inv_sq h0) y

lemma Half.integrable (h : Half M W) (j : ℕ) (s : Q → Bool) (y : ι → ℝ) :
    Integrable (fun U => pdet (rot M U) s * dev M W U s y ^ j) (haarO Q) := by
  refine Integrable.of_bound (C := (y ⬝ᵥ y) ^ j)
    ((pdet_cont M s).measurable.mul ((dev_meas M W s y).pow_const j)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun U => ?_)
  have y0 : 0 ≤ y ⬝ᵥ y := sum_nonneg fun i _ => mul_self_nonneg _
  by_cases h0 : pdet (rot M U) s = 0
  · rw [h0, zero_mul, norm_zero]; positivity
  · have p0 := (h.turn U).pdet_nonneg s
    have p1 : pdet (rot M U) s ≤ 1 := by
      rw [← pdet_sum (rot M U)]
      exact single_le_sum (f := fun s => pdet (rot M U) s) (fun s _ => (h.turn U).pdet_nonneg s)
        (mem_univ s)
    rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg p0]
    calc _ ≤ 1 * (y ⬝ᵥ y) ^ j := mul_le_mul p1 (pow_le_pow_left₀ (abs_nonneg _) (h.dev_le U h0 y) j)
          (pow_nonneg (abs_nonneg _) j) zero_le_one
      _ = _ := one_mul _

/-- The average of (yᵀCy)^j. -/
def mom (M : Matrix Q Q ℝ) (W : Matrix Q ι ℝ) (j : ℕ) (y : ι → ℝ) : ℝ :=
  ∫ U, ∑ s, pdet (rot M U) s * dev M W U s y ^ j ∂haarO Q

/-- The average depends on the length of y only. -/
lemma Half.mom_rot (h : Half M W) (j : ℕ) {y z : ι → ℝ} (hyz : y ⬝ᵥ y = z ⬝ᵥ z) :
    mom M W j y = mom M W j z := by
  obtain ⟨S, hS, hS2, rfl⟩ := reflect hyz
  obtain ⟨R, hR, hRW⟩ := h.lift hS hS2
  unfold mom
  rw [← integral_mul_left_eq_self _ R]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  refine sum_congr rfl fun s _ => ?_
  have a : rot M (R * U) = rot M U := by
    have : rot M (R * U) = U.1ᵀ * rot M R * U.1 := by
      simp only [rot, Submonoid.coe_mul, transpose_mul, Matrix.mul_assoc]
    rw [this, hR]; rfl
  have b : ((R * U : O Q) : Matrix Q Q ℝ)ᵀ * W = U.1ᵀ * W * S := by
    rw [Submonoid.coe_mul, transpose_mul, Matrix.mul_assoc, hRW, Matrix.mul_assoc]
  have c : dev M W (R * U) s y = dev M W U s (S *ᵥ y) := by
    rw [dev, dev, a, b, quad, quad, involution, involution, transpose_mul, hS, Matrix.smul_mulVec,
      Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul, mulVec_mulVec]
    congr 1
    rw [show S *ᵥ y = y ᵥ* S by rw [← mulVec_transpose, hS], ← dotProduct_mulVec, mulVec_mulVec]
    simp only [Matrix.mul_assoc]
  rw [a, c]

/-- Scaling by |y|. -/
lemma Half.mom_eq (h : Half M W) (j : ℕ) (y : ι → ℝ) (i : ι) :
    mom M W j y = (y ⬝ᵥ y) ^ j * mom M W j (e i) := by
  have y0 : 0 ≤ y ⬝ᵥ y := sum_nonneg fun i _ => mul_self_nonneg _
  have l : y ⬝ᵥ y = (√(y ⬝ᵥ y) • e i) ⬝ᵥ (√(y ⬝ᵥ y) • e i) := by
    simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]
    simp [Real.mul_self_sqrt y0]
  rw [h.mom_rot j l, mom, mom, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  simp only [mul_sum, dev, quad_smul, Real.sq_sqrt y0]
  exact sum_congr rfl fun s _ => by ring

/-- Averages of a finite combination. -/
lemma Half.mom_sum (h : Half M W) (j : ℕ) {A : Type*} [Fintype A] (ω : A → ℝ) (y : A → ι → ℝ)
    (i : ι) : ∫ U, ∑ s, pdet (rot M U) s * ∑ a, ω a * dev M W U s (y a) ^ j ∂haarO Q =
      (∑ a, ω a * quad 1 (y a) ^ j) * mom M W j (e i) := by
  have a1 (U : O Q) : ∑ s, pdet (rot M U) s * ∑ a, ω a * dev M W U s (y a) ^ j =
      ∑ a, ω a * ∑ s, pdet (rot M U) s * dev M W U s (y a) ^ j := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun s _ => by ring
  simp only [a1]
  rw [integral_finsetSum _ fun a _ => (integrable_finsetSum _ fun s _ =>
    h.integrable j s (y a)).const_mul (ω a), sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [integral_const_mul, quad_id, mul_assoc, ← h.mom_eq j (y a) i, mom]

/-- The value of an average from an identity for all C with C² = 1. -/
lemma Half.mom_design (h : Half M W) (j : ℕ) {A : Type*} [Fintype A] (ω : A → ℝ)
    (y : A → ι → ℝ) (i : ι) (F : ℝ → ℝ) (c : ℝ)
    (hF : ∀ C : Matrix ι ι ℝ, C.IsSymm → C * C = 1 → ∑ a, ω a * quad C (y a) ^ j = F C.trace)
    (hc : ∀ (M' : Matrix Q Q ℝ) (W' : Matrix Q ι ℝ), Half M' W' →
      ∑ s, pdet M' s * F (2 * ((ones s : ℝ) - M'.trace)) = c) :
    F (Fintype.card ι) * mom M W j (e i) = c := by
  have one := hF 1 (by simp [IsSymm]) (Matrix.one_mul 1)
  rw [trace_one] at one
  rw [← one, ← h.mom_sum j ω y i]
  have : ∀ U : O Q, ∑ s, pdet (rot M U) s * ∑ a, ω a * dev M W U s (y a) ^ j = c := fun U => by
    rw [← hc _ _ (h.turn U)]
    refine sum_congr rfl fun s _ => ?_
    by_cases h0 : pdet (rot M U) s = 0
    · rw [h0, zero_mul, zero_mul]
    · rw [← (h.turn U).inv_trace h0]
      congr 1
      exact hF _ ((h.turn U).inv_symm s) ((h.turn U).inv_sq h0)
  simp only [this, integral_const, probReal_univ, one_smul]

theorem Half.mom_one (h : Half M W) (i : ι) : mom M W 1 (e i) = 0 := by
  have := h.mom_design 1 (fun _ : ι => 1) e i (fun t => t) 0 (fun C _ _ => by
    simp only [pow_one, one_mul, quad_one]; rfl) fun M' W' h' => h'.moments.1
  have n : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
  exact (mul_eq_zero.mp this).resolve_left n.ne'

theorem Half.mom_two (h : Half M W) (i : ι) :
    mom M W 2 (e i) = 3 / (Fintype.card ι + 2) := by
  have := h.mom_design 2 (A := (ι × ι × Bool) ⊕ ι)
    (Sum.elim (fun _ => 1) fun _ => -(4 * Fintype.card ι))
    (Sum.elim (fun a => e a.1 + sg a.2.2 • e a.2.1) e) i
    (fun t => 4 * t ^ 2 + 8 * Fintype.card ι) (12 * Fintype.card ι) (fun C hC h1 => by
      rw [← design_two hC h1]
      simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr, one_mul,
        ← mul_sum]
      ring) fun M' W' h' => by
      simp only [mul_add, sum_add_distrib, ← sum_mul, pdet_sum]
      have e (s : Q → Bool) : pdet M' s * (4 * (2 * ((ones s : ℝ) - M'.trace)) ^ 2) =
        4 * (pdet M' s * (2 * ((ones s : ℝ) - M'.trace)) ^ 2) := by ring
      simp only [e, ← mul_sum, h'.moments.2.1]
      ring
  have n : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
  rw [eq_div_iff (by positivity)]
  have h4 : 4 * (Fintype.card ι : ℝ) * (mom M W 2 (e i) * (Fintype.card ι + 2)) =
      4 * Fintype.card ι * 3 := by linarith
  exact mul_left_cancel₀ (by positivity) h4

theorem Half.mom_three (h : Half M W) (i : ι) : mom M W 3 (e i) = 0 := by
  have := h.mom_design 3 (A := (ι × ι × ι × Bool × Bool) ⊕ (ι × ι × Bool) ⊕ ι)
    (Sum.elim (fun _ => 1) (Sum.elim (fun _ => -(6 * Fintype.card ι))
      fun _ => 12 * (Fintype.card ι : ℝ) ^ 2))
    (Sum.elim (fun a => e a.1 + sg a.2.2.2.1 • e a.2.1 + sg a.2.2.2.2 • e a.2.2.1)
      (Sum.elim (fun a => e a.1 + sg a.2.2 • e a.2.1) e)) i
    (fun t => 24 * t ^ 3 + (144 * Fintype.card ι + 192) * t) 0 (fun C hC h1 => by
      rw [← design_three hC h1]
      simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr, one_mul,
        ← mul_sum]
      ring) fun M' W' h' => by
      have e (s : Q → Bool) : pdet M' s * (24 * (2 * ((ones s : ℝ) - M'.trace)) ^ 3 +
          (144 * Fintype.card ι + 192) * (2 * ((ones s : ℝ) - M'.trace))) =
        24 * (pdet M' s * (2 * ((ones s : ℝ) - M'.trace)) ^ 3) + (144 * Fintype.card ι + 192) *
          (pdet M' s * (2 * ((ones s : ℝ) - M'.trace))) := by ring
      simp only [e, sum_add_distrib, ← mul_sum, h'.moments.2.2, h'.moments.1]
      ring
  have n : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
  exact (mul_eq_zero.mp this).resolve_left (by positivity)

end Bandwidth
