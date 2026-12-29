-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import Bandwidth.Observe

/-! # The number of ones

Its mean, variance and third central moment in terms of traces of the kernel. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Bandwidth
open Finset Matrix
open scoped ComplexOrder

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

section ring
variable {R : Type*} [CommRing R]

/-- The bit as a number. -/
def bit (b : Bool) : R := if b then 1 else 0

lemma bit_mul (b : Bool) : (bit b : R) * bit b = bit b := by cases b <;> simp [bit]

/-- The number of ones. -/
def ones (s : ι → Bool) : R := ∑ i, bit (s i)

/-- Joint inclusion probabilities at distinct sites. -/
lemma mean_prod (A : Matrix ι ι R) {e : κ → ι} (he : Function.Injective e) :
    ∑ s, pdet A s * ∏ k, bit (s (e k)) = (A.submatrix e e).det := by
  have a : pdet (A.submatrix e e) (fun _ => true) = (A.submatrix e e).det := by
    rw [pdet]; congr 1
  rw [← a, ← marginal he, sum_filter]
  refine sum_congr rfl fun s _ => ?_
  by_cases h : (fun i => s (e i)) = fun _ => true
  · have : ∀ k, s (e k) = true := fun k => congrFun h k
    simp [this, bit]
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h, prod_eq_zero (mem_univ k), mul_zero]
    simp only [ne_eq, Bool.not_eq_true] at hk
    simp [bit, hk]

lemma mean_one (A : Matrix ι ι R) (i : ι) : ∑ s, pdet A s * bit (s i) = A i i := by
  have := mean_prod A (e := fun _ : Unit => i) fun _ _ _ => rfl
  simpa [det_unique] using this

/-- The 2 × 2 minor at i, j. -/
def two (A : Matrix ι ι R) (i j : ι) : R := A i i * A j j - A i j * A j i

/-- The 3 × 3 minor at i, j, k. -/
def three (A : Matrix ι ι R) (i j k : ι) : R :=
  A i i * A j j * A k k - A i i * A j k * A k j - A i j * A j i * A k k + A i j * A j k * A k i +
    A i k * A j i * A k j - A i k * A j j * A k i

lemma mean_two (A : Matrix ι ι R) (i j : ι) :
    ∑ s, pdet A s * (bit (s i) * bit (s j)) = two A i j + if i = j then A i i else 0 := by
  rcases eq_or_ne i j with rfl | h
  · simp only [bit_mul, mean_one, two, ite_true]; ring
  · have inj : Function.Injective ![i, j] := by
      intro a b q; fin_cases a <;> fin_cases b <;> simp_all
    have := mean_prod A inj
    simp only [Fin.prod_univ_two, det_fin_two] at this
    rw [ite_eq_right h, add_zero]
    exact this

lemma mean_three (A : Matrix ι ι R) (i j k : ι) :
    ∑ s, pdet A s * (bit (s i) * bit (s j) * bit (s k)) = three A i j k +
      (if i = j then two A i k else 0) + (if j = k then two A i j else 0) +
      (if i = k then two A i j else 0) + if i = j ∧ j = k then A i i else 0 := by
  by_cases h1 : i = j
  · subst h1
    simp only [bit_mul, mean_two]
    by_cases h2 : i = k
    · subst h2; simp only [three, two, ite_true, and_self]; ring
    · simp only [three, two, ite_true, h2, ite_false, and_false]; ring
  · by_cases h2 : j = k
    · subst h2
      simp only [mul_assoc, bit_mul, mean_two]
      simp only [three, two, ite_true, h1, ite_false, false_and]; ring
    · by_cases h3 : i = k
      · subst h3
        have : ∀ s : ι → Bool, (bit (s i) * bit (s j) * bit (s i) : R) = bit (s i) * bit (s j) := by
          intro s; rw [mul_right_comm, bit_mul]
        simp only [this, mean_two]
        simp only [three, two, ite_true, h1, h2, ite_false, and_false]; ring
      · have inj : Function.Injective ![i, j, k] := by
          intro a b q; fin_cases a <;> fin_cases b <;> simp_all [eq_comm]
        have := mean_prod A inj
        simp only [Fin.prod_univ_three, det_fin_three] at this
        simp only [h1, h2, h3, ite_false, add_zero, false_and]
        exact this

lemma count_one (A : Matrix ι ι R) : ∑ s, pdet A s * ones s = A.trace := by
  simp only [ones, mul_sum]
  rw [sum_comm]
  simp [mean_one, trace]

lemma sum_two (A : Matrix ι ι R) :
    ∑ i, ∑ j, two A i j = A.trace ^ 2 - (A * A).trace := by
  simp only [two, sum_sub_distrib, trace, diag_apply, Matrix.mul_apply, sq, sum_mul_sum]

lemma count_two (A : Matrix ι ι R) :
    ∑ s, pdet A s * ones s ^ 2 = A.trace ^ 2 - (A * A).trace + A.trace := by
  have e (s : ι → Bool) : pdet A s * ones s ^ 2 =
      ∑ i, ∑ j, pdet A s * (bit (s i) * bit (s j)) := by
    rw [ones, sq, sum_mul_sum]
    simp only [mul_sum]
  simp only [e]
  rw [sum_comm]
  simp only [fun i => sum_comm (s := univ) (t := univ)
    (f := fun (s : ι → Bool) j => pdet A s * (bit (s i) * bit (s j))), mean_two, sum_add_distrib,
    sum_two]
  simp [trace]

lemma sum_three (A : Matrix ι ι R) : ∑ i, ∑ j, ∑ k, three A i j k =
    A.trace ^ 3 - 3 * A.trace * (A * A).trace + 2 * (A * A * A).trace := by
  have t2 : (A * A).trace = ∑ i, ∑ j, A i j * A j i := by simp [trace, Matrix.mul_apply]
  have t3 : (A * A * A).trace = ∑ i, ∑ j, ∑ k, A i j * A j k * A k i := by
    simp only [trace, diag_apply, Matrix.mul_apply, sum_mul]
    exact sum_congr rfl fun i _ => sum_comm
  have t1 : A.trace = ∑ i, A i i := rfl
  have a1 : ∑ i, ∑ j, ∑ k, A i i * A j j * A k k = A.trace ^ 3 := by
    rw [t1, pow_succ, sq, sum_mul_sum, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun j _ => (mul_sum _ _ _).symm
  have a2 : ∑ i, ∑ j, ∑ k, A i i * A j k * A k j = A.trace * (A * A).trace := by
    rw [t1, t2, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    simp only [mul_sum, mul_assoc]
  have a3 : ∑ i, ∑ j, ∑ k, A i j * A j i * A k k = A.trace * (A * A).trace := by
    rw [t1, t2, mul_comm, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun j _ => (mul_sum _ _ _).symm
  have a5 : ∑ i, ∑ j, ∑ k, A i k * A j i * A k j = (A * A * A).trace := by
    rw [t3]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
  have a6 : ∑ i, ∑ j, ∑ k, A i k * A j j * A k i = A.trace * (A * A).trace := by
    rw [t1, t2, mul_comm, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by ring
  simp only [three, sum_sub_distrib, sum_add_distrib, a1, a2, a3, a5, a6, ← t3]
  ring

lemma count_three (A : Matrix ι ι R) :
    ∑ s, pdet A s * ones s ^ 3 = A.trace ^ 3 - 3 * A.trace * (A * A).trace + 2 * (A * A * A).trace +
      3 * (A.trace ^ 2 - (A * A).trace) + A.trace := by
  have e (s : ι → Bool) : pdet A s * ones s ^ 3 =
      ∑ i, ∑ j, ∑ k, pdet A s * (bit (s i) * bit (s j) * bit (s k)) := by
    have : (ones s : R) ^ 3 = ∑ i, ∑ j, ∑ k, bit (s i) * bit (s j) * bit (s k) := by
      simp only [ones]
      rw [pow_succ, sq, sum_mul_sum, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_mul]
      exact sum_congr rfl fun j _ => mul_sum _ _ _
    simp only [this, mul_sum]
  simp only [e]
  rw [sum_comm]
  have f (i : ι) : ∑ s, ∑ j, ∑ k, pdet A s * (bit (s i) * bit (s j) * bit (s k)) =
      ∑ j, ∑ k, ∑ s, pdet A s * (bit (s i) * bit (s j) * bit (s k)) := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_comm
  simp only [f, mean_three, sum_add_distrib, sum_three]
  have b1 : ∑ i, ∑ j, ∑ k, (if i = j then two A i k else 0) = ∑ i, ∑ k, two A i k := by
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun k _ => by simp
  have b2 : ∑ i, ∑ j, ∑ k, (if j = k then two A i j else 0) = ∑ i, ∑ k, two A i k := by simp
  have b3 : ∑ i, ∑ j, ∑ k, (if i = k then two A i j else 0) = ∑ i, ∑ k, two A i k := by simp
  have b4 : ∑ i, ∑ j, ∑ k, (if i = j ∧ j = k then A i i else 0) = A.trace := by
    simp [ite_and, trace]
  rw [b1, b2, b3, b4, sum_two]
  ring

/-- The variance is tr(A - A²). -/
theorem variance (A : Matrix ι ι R) :
    ∑ s, pdet A s * (ones s - A.trace) ^ 2 = A.trace - (A * A).trace := by
  have e (s : ι → Bool) : pdet A s * (ones s - A.trace) ^ 2 = pdet A s * ones s ^ 2 -
      2 * A.trace * (pdet A s * ones s) + A.trace ^ 2 * pdet A s := by ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, count_one, count_two, pdet_sum]
  ring

/-- The third central moment is tr(A - 3A² + 2A³). -/
theorem third (A : Matrix ι ι R) :
    ∑ s, pdet A s * (ones s - A.trace) ^ 3 =
      A.trace - 3 * (A * A).trace + 2 * (A * A * A).trace := by
  have e (s : ι → Bool) : pdet A s * (ones s - A.trace) ^ 3 = pdet A s * ones s ^ 3 -
      3 * A.trace * (pdet A s * ones s ^ 2) + 3 * A.trace ^ 2 * (pdet A s * ones s) -
      A.trace ^ 3 * pdet A s := by ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, count_one, count_two, count_three,
    pdet_sum]
  ring

end ring
end Bandwidth
