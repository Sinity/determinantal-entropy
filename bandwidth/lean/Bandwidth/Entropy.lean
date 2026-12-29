-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import Bandwidth.Observe
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-! # Entropy of one bit given finitely many outcomes

`eta x y` is (x + y) h(x/(x+y)) for the binary entropy h. Sums of it over the outcomes are
conditional entropies. The loss of information is bounded by twice the standard deviation of the
prediction. -/
noncomputable section
namespace Bandwidth
open Finset Real

def eta (x y : ℝ) : ℝ := negMulLog x + negMulLog y - negMulLog (x + y)

lemma eta_comm (x y : ℝ) : eta x y = eta y x := by unfold eta; rw [add_comm x y]; ring

/-- The variance of the bit after an outcome, times its probability. -/
def spread (x y : ℝ) : ℝ := x * y / (x + y)

/-- The second moment of the prediction. -/
def second (x y : ℝ) : ℝ := x ^ 2 / (x + y)

lemma eta_hom : Hom eta := by
  intro c x y _
  simp only [eta, ← mul_add, negMulLog_mul]
  ring

lemma second_hom : Hom second := by
  intro c x y _
  rcases eq_or_ne c 0 with rfl | h
  · simp [second]
  · simp only [second, ← mul_add]
    rw [mul_pow, sq c, mul_assoc, mul_div_mul_left _ _ h, mul_div_assoc]

lemma spread_hom : Hom spread := by
  intro c x y _
  rcases eq_or_ne c 0 with rfl | h
  · simp [spread]
  · simp only [spread, ← mul_add]
    rw [mul_mul_mul_comm, mul_assoc, mul_div_mul_left _ _ h, mul_div_assoc]

/-- x log(x/r) ≥ x log t + x - rt for t > 0. -/
lemma gibbs {x r t : ℝ} (hx : 0 ≤ x) (hr : x ≤ r) (ht : 0 ≤ t) (h : 0 < x → 0 < t) :
    x * log t + x - r * t ≤ x * log x - x * log r := by
  rcases hx.eq_or_lt with rfl | hx
  · simp only [zero_mul, zero_add, zero_sub, sub_zero]
    have := mul_nonneg hr ht
    linarith
  · have ht := h hx
    have hr0 : 0 < r := hx.trans_le hr
    have l := log_le_sub_one_of_pos (show 0 < t * r / x by positivity)
    rw [log_div (by positivity) hx.ne', log_mul ht.ne' hr0.ne'] at l
    have := mul_le_mul_of_nonneg_left l hx.le
    have e : x * (t * r / x - 1) = t * r - x := by field_simp
    rw [e] at this
    linarith

/-- The entropy is at most the expected logarithmic loss of the prediction t. -/
lemma eta_le {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h0 : 0 ≤ t) (h1 : t ≤ 1) (h : 0 < x → 0 < t)
    (h' : 0 < y → t < 1) : eta x y ≤ -(x * log t) - y * log (1 - t) := by
  have a := gibbs (r := x + y) hx (by linarith) h0 h
  have b := gibbs (r := x + y) hy (by linarith) (sub_nonneg.mpr h1) fun q => sub_pos.mpr (h' q)
  simp only [eta, negMulLog]
  linarith

lemma eta_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    eta x y = -(x * log (x / (x + y))) - y * log (y / (x + y)) := by
  rcases hx.eq_or_lt with rfl | hx
  · rcases hy.eq_or_lt with rfl | hy
    · simp [eta]
    · simp [eta, hy.ne', negMulLog]
  rcases hy.eq_or_lt with rfl | hy
  · simp [eta, hx.ne', negMulLog]
  have : 0 < x + y := by positivity
  rw [log_div hx.ne' this.ne', log_div hy.ne' this.ne']
  simp only [eta, negMulLog]
  ring

lemma eta_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ eta x y := by
  rw [eta_eq hx hy]
  have a : log (x / (x + y)) ≤ 0 :=
    log_nonpos (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))
  have b : log (y / (x + y)) ≤ 0 :=
    log_nonpos (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))
  nlinarith [mul_nonneg hx (neg_nonneg.mpr a), mul_nonneg hy (neg_nonneg.mpr b)]

lemma eta_le_log_two {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : eta x y ≤ (x + y) * log 2 := by
  have := eta_le (t := 1 / 2) hx hy (by norm_num) (by norm_num) (fun _ => by norm_num)
    fun _ => by norm_num
  have e : log (1 - 1 / 2 : ℝ) = -log 2 := by rw [← log_inv]; norm_num
  have f : log (1 / 2 : ℝ) = -log 2 := by rw [← log_inv]; norm_num
  rw [e, f] at this
  linarith

/-- The entropy function is the perspective of a concave function. -/
theorem eta_persp : Persp eta := by
  refine ⟨eta_hom, fun x y x' y' hx hy hx' hy' => ?_⟩
  have hX : 0 ≤ x + x' := by positivity
  have hY : 0 ≤ y + y' := by positivity
  rcases (add_nonneg hX hY).eq_or_lt with h | h
  · have : x = 0 := by linarith
    have : y = 0 := by linarith
    have : x' = 0 := by linarith
    have : y' = 0 := by linarith
    subst_vars; simp [eta]
  set t := (x + x') / (x + x' + (y + y'))
  have t0 : 0 ≤ t := by positivity
  have e : 1 - t = (y + y') / (x + x' + (y + y')) := by simp only [t]; field_simp; ring
  have t1 : 0 ≤ 1 - t := by rw [e]; positivity
  have pt : 0 < x + x' → 0 < t := fun q => by positivity
  have pt' : 0 < y + y' → t < 1 := fun q => by
    have : 0 < 1 - t := by rw [e]; positivity
    linarith
  have a := eta_le hx hy t0 (by linarith) (fun q => pt (by linarith)) fun q => pt' (by linarith)
  have b := eta_le hx' hy' t0 (by linarith) (fun q => pt (by linarith)) fun q => pt' (by linarith)
  rw [eta_eq hX hY, ← e]
  change _ ≤ -((x + x') * log t) - _
  linarith

lemma log_one_add_sq_le {t : ℝ} (ht : 0 ≤ t) : log (1 + t ^ 2) ≤ t := by
  rw [log_le_iff_le_exp (by positivity)]
  have a := quadratic_le_exp_of_nonneg (x := t / 2) (by positivity)
  have b : exp t = exp (t / 2) ^ 2 := by rw [← exp_natCast_mul]; congr 1; push_cast; ring
  rw [b]
  have c : (1 + t / 2 + (t / 2) ^ 2 / 2) ^ 2 ≤ exp (t / 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) a 2
  refine le_trans ?_ c
  have : (1 + t / 2 + (t / 2) ^ 2 / 2) ^ 2 - (1 + t ^ 2) =
      t * ((1 - t / 4) ^ 2 + t ^ 2 / 16 + t ^ 3 / 64) := by ring
  have : 0 ≤ t * ((1 - t / 4) ^ 2 + t ^ 2 / 16 + t ^ 3 / 64) := by positivity
  linarith

variable {α : Type*} [Fintype α]

/-- One half of the information. -/
lemma half {J r : α → ℝ} (hJ : ∀ a, 0 ≤ J a) (hr : ∀ a, J a ≤ r a) {p σ : ℝ} (hp : ∑ a, J a = p)
    (hσ : 0 ≤ σ) (h : ∑ a, J a ^ 2 / r a = p ^ 2 + σ ^ 2) :
    ∑ a, (J a * log (J a) - J a * log (r a)) ≤ p * log p + σ := by
  have p0 : 0 ≤ p := by rw [← hp]; exact sum_nonneg fun a _ => hJ a
  rcases p0.eq_or_lt with q | p0
  · have : ∀ a, J a = 0 := fun a =>
      (sum_eq_zero_iff_of_nonneg fun a _ => hJ a).mp (hp.trans q.symm) a (mem_univ a)
    simp [this, ← q, hσ]
  set l := 1 + (σ / p) ^ 2
  have l0 : 0 < l := by positivity
  have k (a : α) : J a * log (J a) - J a * log (r a) ≤
      J a ^ 2 / r a / (p * l) - J a + J a * (log p + log l) := by
    rcases (hJ a).eq_or_lt with q | q
    · simp [← q]
    · have r0 : 0 < r a := q.trans_le (hr a)
      have L := log_le_sub_one_of_pos (show 0 < J a / (r a * (p * l)) by positivity)
      rw [log_div q.ne' (by positivity), log_mul r0.ne' (by positivity),
        log_mul p0.ne' l0.ne'] at L
      have := mul_le_mul_of_nonneg_left L q.le
      have e : J a * (J a / (r a * (p * l)) - 1) = J a ^ 2 / r a / (p * l) - J a := by
        field_simp
      rw [e] at this
      linarith
  refine (sum_le_sum fun a _ => k a).trans ?_
  rw [sum_add_distrib, sum_sub_distrib, ← sum_div, ← sum_mul, hp, h]
  have e : (p ^ 2 + σ ^ 2) / (p * l) = p := by
    simp only [l]; field_simp
  have := mul_le_mul_of_nonneg_left (log_one_add_sq_le (div_nonneg hσ p0.le)) p0.le
  rw [mul_div_cancel₀ _ p0.ne'] at this
  rw [e]
  linarith

/-- The information about a bit is at most twice the standard deviation of its prediction. -/
theorem information {x y : α → ℝ} (hx : ∀ a, 0 ≤ x a) (hy : ∀ a, 0 ≤ y a) {p σ : ℝ}
    (hp : ∑ a, x a = p) (hp' : ∑ a, y a = 1 - p) (hσ : 0 ≤ σ)
    (h : ∑ a, second (x a) (y a) ≤ p ^ 2 + σ ^ 2) :
    eta p (1 - p) - ∑ a, eta (x a) (y a) ≤ 2 * σ := by
  have x2 : ∀ a, x a ^ 2 / (x a + y a) - 2 * p * x a + p ^ 2 * (x a + y a) =
      (x a + y a) * (x a / (x a + y a) - p) ^ 2 := fun a => by
    rcases (add_nonneg (hx a) (hy a)).eq_or_lt with q | q
    · have h1 : x a = 0 := by linarith [hx a, hy a]
      have h2 : y a = 0 := by linarith [hx a, hy a]
      simp [h1, h2]
    · field_simp; ring
  have lo : p ^ 2 ≤ ∑ a, x a ^ 2 / (x a + y a) := by
    have : 0 ≤ ∑ a, (x a ^ 2 / (x a + y a) - 2 * p * x a + p ^ 2 * (x a + y a)) :=
      sum_nonneg fun a _ => by
        rw [x2]; exact mul_nonneg (add_nonneg (hx a) (hy a)) (sq_nonneg _)
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, hp, hp'] at this
    linarith
  set τ := √(∑ a, x a ^ 2 / (x a + y a) - p ^ 2)
  have t2 : ∑ a, x a ^ 2 / (x a + y a) = p ^ 2 + τ ^ 2 := by
    rw [sq_sqrt (by linarith)]; ring
  have tσ : τ ≤ σ := by
    refine abs_le_of_sq_le_sq' ?_ hσ |>.2
    have : ∑ a, x a ^ 2 / (x a + y a) ≤ p ^ 2 + σ ^ 2 := h
    linarith
  have y2 : ∑ a, y a ^ 2 / (x a + y a) = (1 - p) ^ 2 + τ ^ 2 := by
    have : ∀ a, y a ^ 2 / (x a + y a) = y a - x a + x a ^ 2 / (x a + y a) := fun a => by
      rcases (add_nonneg (hx a) (hy a)).eq_or_lt with q | q
      · have h1 : x a = 0 := by linarith [hx a, hy a]
        have h2 : y a = 0 := by linarith [hx a, hy a]
        simp [h1, h2]
      · field_simp; ring
    simp only [this]
    rw [sum_add_distrib, sum_sub_distrib, hp, hp', t2]; ring
  have a := half hx (fun a => by linarith [hy a]) hp (sqrt_nonneg _) t2
  have b := half hy (r := fun a => x a + y a) (fun a => by linarith [hx a]) hp' (sqrt_nonneg _) y2
  have e : ∑ a, eta (x a) (y a) = -∑ a, (x a * log (x a) - x a * log (x a + y a)) -
      ∑ a, (y a * log (y a) - y a * log (x a + y a)) := by
    rw [← sum_neg_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    simp only [eta, negMulLog]; ring
  rw [e]
  simp only [eta, negMulLog, add_sub_cancel, log_one]
  linarith

end Bandwidth
