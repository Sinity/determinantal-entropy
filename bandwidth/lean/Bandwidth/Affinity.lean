-- Copy of bandwidth/Affinity.lean, branch public/determinantal-entropy, commit
-- 4694fc0240ae53c81e04f4023f42fbf6033786d6. Only the three #print lines are removed.
-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The two-law test in Proof.md, including a slightly weaker rational
constant for the two-mark step. The vectors p,q are square roots of laws.
The statements also allow signed real unit vectors. -/
namespace Bridge
open Finset
noncomputable section
variable {ι : Type*} [Fintype ι]

def overlap (p q : ι → ℝ) : ℝ := ∑ i, p i * q i
def mean (p Y : ι → ℝ) : ℝ := ∑ i, Y i * (p i)^2
def variance (p Y : ι → ℝ) : ℝ := ∑ i, ((Y i - mean p Y) * p i)^2
def mix (p q Y : ι → ℝ) : ℝ := ∑ i, Y i * (p i * q i)

private theorem centered (p q Y : ι → ℝ)
    (hp : ∑ i, (p i)^2 = 1) (hq : ∑ i, (q i)^2 = 1) :
    (mix p q Y - mean p Y * overlap p q)^2 ≤
      variance p Y * (1 - (overlap p q)^2) := by
  let a := overlap p q
  let b := mean p Y
  have ha : ∑ i, p i * q i = a := rfl
  have hb : ∑ i, Y i * (p i)^2 = b := rfl
  have res : ∑ i, (q i - a * p i)^2 = 1 - a^2 := by
    calc
      _ = ∑ i, ((q i)^2 - (2*a) * (p i * q i) + a^2 * (p i)^2) := by
        apply sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hq, ha, hp]
        ring
  have proj : ∑ i, ((Y i - b) * p i) * (q i - a * p i) =
      mix p q Y - b * a := by
    calc
      _ = ∑ i, (Y i * (p i * q i) - b * (p i * q i) -
          a * (Y i * (p i)^2) + (a*b) * (p i)^2) := by
        apply sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum,
          ← mul_sum, ← mul_sum, ha, hb, hp]
        change mix p q Y - b * a - a * b + a * b * 1 = _
        ring
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun i => (Y i - b) * p i)
    (fun i => q i - a * p i)
  rw [proj, res] at cs
  exact cs

/-- Equation (5), without dividing by the variance or requiring full support. -/
theorem affinity_sq (p q Y : ι → ℝ) (m : ℝ)
    (hp : ∑ i, (p i)^2 = 1) (hq : ∑ i, (q i)^2 = 1)
    (vp : 4 * variance p Y ≤ m) (vq : 4 * variance q Y ≤ m) :
    (m + (mean p Y - mean q Y)^2) * (overlap p q)^2 ≤ m := by
  have t := centered p q Y hp hq
  have u := centered q p Y hq hp
  have hs : overlap q p = overlap p q := by
    unfold overlap
    apply sum_congr rfl
    intro i _
    exact mul_comm _ _
  have ht : mix q p Y = mix p q Y := by
    unfold mix
    apply sum_congr rfl
    intro i _
    rw [mul_comm (q i) (p i)]
  rw [hs, ht] at u
  have nn : 0 ≤ 1 - (overlap p q)^2 := by
    have cs := sum_mul_sq_le_sq_mul_sq univ p q
    rw [hp,hq] at cs
    unfold overlap
    linarith only [cs]
  have v := mul_le_mul_of_nonneg_right vp nn
  have w := mul_le_mul_of_nonneg_right vq nn
  linarith only [v,w,t,u,sq_nonneg (2 * mix p q Y -
    (mean p Y + mean q Y) * overlap p q)]

private theorem loss {m A d : ℝ} (hm : 1 ≤ m) (hd : d^2 ≤ 1)
    (h : (m + d^2) * A^2 ≤ m) : d^2 ≤ 4*m*(1-A) := by
  have h0 : 0 < m := by linarith
  have h1 : A^2 ≤ 1 := by
    apply le_of_mul_le_mul_left _ h0
    linarith only [h, mul_nonneg (sq_nonneg d) (sq_nonneg A)]
  have h2 := mul_le_mul_of_nonneg_right (hd.trans hm) (sub_nonneg.mpr h1)
  have h3 := mul_nonneg h0.le (sq_nonneg (1-A))
  linarith only [h,h2,h3]

/-- A rational version of (9)-(10). d and e are the signed differences
of the count means. Their absolute values are squared restricted mark
lengths. The final hypothesis is the weighted mean shift bound. -/
theorem split_step (p q r Y : ι → ℝ) (m a c : ℝ)
    (hp : ∑ i, (p i)^2 = 1) (hq : ∑ i, (q i)^2 = 1) (hr : ∑ i, (r i)^2 = 1)
    (vp : 4 * variance p Y ≤ m) (vq : 4 * variance q Y ≤ m)
    (vr : 4 * variance r Y ≤ m) (hm : 1 ≤ m) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (d e : ℝ) (hd : mean p Y - mean q Y = d) (he : mean r Y - mean p Y = e)
    (hd1 : d^2 ≤ 1) (he1 : e^2 ≤ 1) (mass : a+c ≤ 2*(a*d+c*e)) :
    16*m*(a * overlap p q + c * overlap p r) ≤ (16*m-1)*(a+c) := by
  have l := affinity_sq p q Y m hp hq vp vq
  have k := affinity_sq p r Y m hp hr vp vr
  rw [hd] at l
  rw [show mean p Y - mean r Y = -e by linarith only [he], neg_sq] at k
  have l' := mul_le_mul_of_nonneg_left (loss hm hd1 l) ha
  have k' := mul_le_mul_of_nonneg_left (loss hm he1 k) hc
  linarith only [l', k', mass, mul_nonneg ha (sq_nonneg (2*d-1)),
    mul_nonneg hc (sq_nonneg (2*e-1))]

/-- A boundary check. Disjoint laws on two outcomes can have zero variance
and nonzero shift. The squared affinity estimate then attains equality. -/
theorem disjoint_boundary :
    let p : Bool → ℝ := fun b => if b then 1 else 0
    let q : Bool → ℝ := fun b => if b then 0 else 1
    let y : Bool → ℝ := fun b => if b then 1 else 0
    (∑ i, (p i)^2) = 1 ∧ (∑ i, (q i)^2) = 1 ∧
    variance p y = 0 ∧ variance q y = 0 ∧
    mean p y - mean q y = 1 ∧ overlap p q = 0 := by
  norm_num [variance, mean, overlap, Fintype.sum_bool]

end
end Bridge

