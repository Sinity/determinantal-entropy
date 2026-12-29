-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import Bandwidth.Statement
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Numerical inequalities -/
noncomputable section
namespace Bandwidth
open Real

lemma ρ_pos {m : ℕ} (hm : 1 ≤ m) : 0 < ρ m := by
  have : (1:ℝ) ≤ m := by exact_mod_cast hm
  exact rpow_pos_of_pos (by positivity) _

lemma ρ_sq {m : ℕ} (hm : 1 ≤ m) : ρ m ^ 2 = 4 * m / (4 * m + 1) := by
  have : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h : (0:ℝ) < 1 + 1 / (4 * m) := by positivity
  rw [ρ, ← rpow_natCast, ← rpow_mul h.le]
  norm_num
  rw [rpow_neg_one]
  field_simp

lemma ρ_le_one {m : ℕ} (hm : 1 ≤ m) : ρ m ≤ 1 := by
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have : ρ m ^ 2 ≤ 1 := by
    rw [ρ_sq hm, div_le_one (by positivity)]; linarith
  nlinarith [ρ_pos hm]

/-- The polynomial inequality behind the convexity of 1 - (1 + t⁴/m)^(-1/2). -/
lemma tangent_poly {n y : ℝ} (hn : 4 ≤ n) (h0 : 0 ≤ y) (h1 : y ≤ 3 / 2) :
    (n + 1) ^ 3 ≤ (n + 3 - 2 * y) ^ 2 * (n + y ^ 4) := by
  obtain ⟨z, rfl⟩ : ∃ z, y = 1 + z := ⟨y - 1, by ring⟩
  obtain ⟨N, rfl⟩ : ∃ N, n = N - 1 := ⟨n + 1, by ring⟩
  have hN : 5 ≤ N := by linarith
  have hz : -1 ≤ z := by linarith
  have hz' : z ≤ 1 / 2 := by linarith
  have e : (N - 1 + 3 - 2 * (1 + z)) ^ 2 * (N - 1 + (1 + z) ^ 4) - (N - 1 + 1) ^ 3 =
      z ^ 2 * (N ^ 2 * (6 + 4 * z + z ^ 2) - 4 * N * (4 + 6 * z + 4 * z ^ 2 + z ^ 3) +
        4 * (N + 4 * z + 6 * z ^ 2 + 4 * z ^ 3 + z ^ 4)) := by ring
  have a : 0 ≤ 6 + 4 * z + z ^ 2 := by nlinarith
  have b : N * (5 * (6 + 4 * z + z ^ 2)) ≤ N ^ 2 * (6 + 4 * z + z ^ 2) := by
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ N) a) (by linarith : (0:ℝ) ≤ N - 5)]
  have c : 12 ≤ 18 - 4 * z - 11 * z ^ 2 - 4 * z ^ 3 := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 + z) (by linarith : (0:ℝ) ≤ 1 / 2 - z),
      mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ 1 + z) (by linarith : (0:ℝ) ≤ 1 / 2 - z))
        (by linarith : (0:ℝ) ≤ 1 + z)]
  have d : N * 12 ≤ N * (18 - 4 * z - 11 * z ^ 2 - 4 * z ^ 3) :=
    mul_le_mul_of_nonneg_left c (by linarith)
  have f : -16 ≤ 16 * z + 24 * z ^ 2 + 16 * z ^ 3 + 4 * z ^ 4 := by
    nlinarith [sq_nonneg z, sq_nonneg (z ^ 2 + 2 * z), sq_nonneg (z + 1)]
  have g : 0 ≤ N ^ 2 * (6 + 4 * z + z ^ 2) - 4 * N * (4 + 6 * z + 4 * z ^ 2 + z ^ 3) +
      4 * (N + 4 * z + 6 * z ^ 2 + 4 * z ^ 3 + z ^ 4) := by linarith
  have := mul_nonneg (sq_nonneg z) g
  linarith

/-- One of the two tests: the affinity A is below the tangent line at t = 1/√2. -/
lemma tangent {m : ℕ} (hm : 1 ≤ m) {a U A : ℝ} (ha : 0 ≤ a) (hU : 0 ≤ U) (hUa : U ≤ a)
    (h : (m * a ^ 4 + U ^ 4) * A ^ 2 ≤ m * a ^ 4) :
    a * A ≤ ρ m * (a * (1 + 2 / (4 * m + 1)) - 2 / (4 * m + 1) * (√2 * U)) := by
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  rcases ha.eq_or_lt with rfl | ha
  · obtain rfl : U = 0 := le_antisymm hUa hU
    simp
  have s2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have s2p : 0 < √2 := by positivity
  have s2l : √2 ≤ 3 / 2 := by rw [sqrt_le_left (by norm_num)]; norm_num
  obtain ⟨y, hy⟩ : ∃ y, √2 * U = y * a := ⟨√2 * U / a, by field_simp⟩
  have y0 : 0 ≤ y := by
    by_contra q
    nlinarith [mul_nonneg s2p.le hU, mul_pos_of_neg_of_neg (not_le.mp q) (neg_lt_zero.mpr ha)]
  have y1 : y ≤ 3 / 2 := by
    have : y * a ≤ 3 / 2 * a := by rw [← hy]; nlinarith
    exact le_of_mul_le_mul_right this ha
  have u4 : U ^ 4 = y ^ 4 * a ^ 4 / 4 := by
    have : (√2 * U) ^ 4 = (y * a) ^ 4 := by rw [hy]
    have s4 : √2 ^ 4 = 4 := by rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, s2]; norm_num
    rw [mul_pow, s4, mul_pow] at this
    linarith
  have a4 : 0 < a ^ 4 := by positivity
  have hA : (4 * m + y ^ 4) * A ^ 2 ≤ 4 * m := by
    rw [u4] at h
    have : a ^ 4 * ((4 * m + y ^ 4) * A ^ 2) ≤ a ^ 4 * (4 * m) := by nlinarith
    exact le_of_mul_le_mul_left this a4
  have p := tangent_poly (n := 4 * m) (by linarith) y0 y1
  have hN : (0:ℝ) < 4 * m + 1 := by positivity
  have L0 : 0 ≤ (4 * m + 3 - 2 * y) / (4 * m + 1 : ℝ) := by
    apply div_nonneg _ hN.le; linarith
  have key : A ≤ ρ m * ((4 * m + 3 - 2 * y) / (4 * m + 1)) := by
    refine abs_le_of_sq_le_sq' ?_ (mul_nonneg (ρ_pos hm).le L0) |>.2
    rw [mul_pow, ρ_sq hm, div_pow]
    have q : (0:ℝ) < 4 * m + y ^ 4 := by positivity
    refine le_of_mul_le_mul_left (hA.trans ?_) q
    rw [div_mul_div_comm, mul_div_assoc', le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left p (by positivity : (0:ℝ) ≤ 4 * m)]
  calc a * A ≤ a * (ρ m * ((4 * m + 3 - 2 * y) / (4 * m + 1))) :=
        mul_le_mul_of_nonneg_left key ha.le
    _ = _ := by rw [hy]; field_simp; ring

/-- Both tests together, displays (9) and (10). -/
lemma two_tests {m : ℕ} (hm : 1 ≤ m) {a c U V A C : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hU : 0 ≤ U)
    (hV : 0 ≤ V) (hUa : U ≤ a) (hVc : V ≤ c) (hA : (m * a ^ 4 + U ^ 4) * A ^ 2 ≤ m * a ^ 4)
    (hC : (m * c ^ 4 + V ^ 4) * C ^ 2 ≤ m * c ^ 4) (h : a + c ≤ √2 * (U + V)) :
    a * A + c * C ≤ ρ m * (a + c) := by
  have h1 := tangent hm ha hU hUa hA
  have h2 := tangent hm hc hV hVc hC
  have k : (0:ℝ) ≤ 2 / (4 * m + 1) := by positivity
  have r := ρ_pos hm
  have := mul_nonneg (mul_nonneg r.le k) (sub_nonneg.mpr h)
  nlinarith

/-- The last inequality in (1). -/
lemma rate {b : ℕ} (hb : 1 ≤ b) (w : ℕ) :
    √2 * ρ b ^ (w / b) ≤ √(5 / 2) * exp (-(w : ℝ) / (10 * (b : ℝ) ^ 2)) := by
  have h1 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hr : ρ b ≤ exp (-(1 / (10 * b))) := by
    have x : (0:ℝ) < 1 + 1 / (4 * b) := by positivity
    rw [ρ, ← exp_log x, ← exp_mul, exp_le_exp]
    have := one_sub_inv_le_log_of_pos x
    have e : 1 / (5 * (b:ℝ)) ≤ 1 - (1 + 1 / (4 * (b:ℝ)))⁻¹ := by
      rw [show 1 - (1 + 1 / (4 * (b:ℝ)))⁻¹ = 1 / (4 * b + 1) by field_simp; ring]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have f : 1 / (10 * (b:ℝ)) = 1 / (5 * b) / 2 := by field_simp; norm_num
    rw [f]; linarith
  have fl : (w:ℝ) / b - 1 ≤ ((w / b : ℕ) : ℝ) := by
    have e : (b:ℝ) * ((w / b : ℕ) : ℝ) + ((w % b : ℕ) : ℝ) = w := by exact_mod_cast Nat.div_add_mod w b
    have l : ((w % b : ℕ) : ℝ) ≤ b := by exact_mod_cast (Nat.mod_lt w (by omega)).le
    rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
    linarith
  have p : ρ b ^ (w / b) ≤ exp (1 / 10) * exp (-(w : ℝ) / (10 * (b : ℝ) ^ 2)) := by
    calc ρ b ^ (w / b) ≤ exp (-(1 / (10 * b))) ^ (w / b) :=
          pow_le_pow_left₀ (ρ_pos hb).le hr _
      _ = exp (((w / b : ℕ) : ℝ) * -(1 / (10 * b))) := (exp_natCast_mul _ _).symm
      _ ≤ exp (1 / 10 + -(w : ℝ) / (10 * (b : ℝ) ^ 2)) := by
        rw [exp_le_exp]
        have := mul_le_mul_of_nonneg_right fl (by positivity : (0:ℝ) ≤ 1 / (10 * b))
        have e : ((w:ℝ) / b - 1) * (1 / (10 * b)) = w / (10 * (b:ℝ) ^ 2) - 1 / (10 * b) := by
          field_simp
        have : 1 / (10 * (b:ℝ)) ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) (by linarith)
        have : -(w : ℝ) / (10 * (b : ℝ) ^ 2) = -(w / (10 * (b:ℝ) ^ 2)) := neg_div _ _
        linarith
      _ = _ := exp_add _ _
  have q : √2 * exp (1 / 10) ≤ √(5 / 2) := by
    refine le_sqrt_of_sq_le ?_
    rw [mul_pow, sq_sqrt (by norm_num), ← exp_natCast_mul]
    have : exp (((2:ℕ):ℝ) * (1 / 10)) ≤ 5 / 4 := by
      have := exp_bound_div_one_sub_of_interval (x := 1/5) (by norm_num) (by norm_num)
      norm_num at this ⊢; linarith
    linarith
  calc √2 * ρ b ^ (w / b) ≤ √2 * (exp (1 / 10) * exp (-(w : ℝ) / (10 * (b : ℝ) ^ 2))) :=
        mul_le_mul_of_nonneg_left p (sqrt_nonneg _)
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right q (exp_pos _).le

end Bandwidth
