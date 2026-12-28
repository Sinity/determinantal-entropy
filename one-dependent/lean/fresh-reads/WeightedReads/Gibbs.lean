-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import WeightedReads.Statement
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Finite entropies of the marginals of a weight on words, from one inequality of Gibbs type. -/

open Finset
noncomputable section
namespace WeightedReads

variable {α : Type*} {n : ℕ}

/-- Two words agree on a set of site numbers. -/
def Agree (A : Finset ℕ) (x y : Fin n → α) : Prop := ∀ i : Fin n, (i : ℕ) ∈ A → x i = y i

namespace Agree
variable {A B : Finset ℕ} {x y z : Fin n → α}
lemma refl (A : Finset ℕ) (x : Fin n → α) : Agree A x x := fun _ _ => rfl
lemma symm (h : Agree A x y) : Agree A y x := fun i hi => (h i hi).symm
lemma trans (h : Agree A x y) (k : Agree A y z) : Agree A x z := fun i hi => (h i hi).trans (k i hi)
lemma mono (hab : A ⊆ B) (h : Agree B x y) : Agree A x y := fun i hi => h i (hab hi)
end Agree

lemma agree_insert {A : Finset ℕ} {i : Fin n} {x y : Fin n → α} :
    Agree (insert (i : ℕ) A) x y ↔ Agree A x y ∧ x i = y i := by
  refine ⟨fun h => ⟨h.mono (subset_insert _ _), h i (mem_insert_self _ _)⟩, fun h j hj => ?_⟩
  rcases mem_insert.mp hj with e | hj
  · rw [Fin.ext e]; exact h.2
  · exact h.1 j hj

variable [Fintype α]

open Classical in
/-- The weight of all words that agree with `x` on `A`. -/
def mass (μ : (Fin n → α) → ℝ) (A : Finset ℕ) (x : Fin n → α) : ℝ := ∑ y with Agree A y x, μ y

variable {μ : (Fin n → α) → ℝ}

lemma mass_congr {A : Finset ℕ} {x y : Fin n → α} (h : Agree A x y) : mass μ A x = mass μ A y := by
  classical
  unfold mass
  congr 1
  ext z
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun k => k.trans h, fun k => k.trans h.symm⟩

lemma mass_nonneg (h0 : ∀ x, 0 ≤ μ x) (A : Finset ℕ) (x : Fin n → α) : 0 ≤ mass μ A x :=
  sum_nonneg fun y _ => h0 y

lemma mass_anti (h0 : ∀ x, 0 ≤ μ x) {A B : Finset ℕ} (hab : A ⊆ B) (x : Fin n → α) :
    mass μ B x ≤ mass μ A x := by
  classical
  refine sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun y _ _ => h0 y
  simp only [mem_filter, mem_univ, true_and] at hy ⊢
  exact hy.mono hab

lemma le_mass (h0 : ∀ x, 0 ≤ μ x) (A : Finset ℕ) (x : Fin n → α) : μ x ≤ mass μ A x := by
  classical
  exact single_le_sum (f := μ) (fun y _ => h0 y) (by simp [Agree.refl])

lemma mass_pos (h0 : ∀ x, 0 ≤ μ x) (A : Finset ℕ) {x : Fin n → α} (hx : 0 < μ x) :
    0 < mass μ A x := hx.trans_le (le_mass h0 A x)

lemma mass_empty (x : Fin n → α) : mass μ ∅ x = ∑ y, μ y := by
  classical
  unfold mass
  congr 1
  ext y
  simp [Agree]

/-- The weight of a class splits according to the symbol at one further site. -/
lemma mass_split (A : Finset ℕ) (i : Fin n) (x : Fin n → α) :
    ∑ a, mass μ (insert (i : ℕ) A) (Function.update x i a) = mass μ A x ∨ (i : ℕ) ∈ A := by
  classical
  by_cases hi : (i : ℕ) ∈ A
  · exact .inr hi
  left
  unfold mass
  rw [← sum_fiberwise (univ.filter fun y => Agree A y x) (fun y => y i)]
  refine sum_congr rfl fun a _ => ?_
  congr 1
  ext y
  simp only [mem_filter, mem_univ, true_and, agree_insert, Function.update_self]
  refine and_congr_left fun _ => ?_
  have : Agree A (Function.update x i a) x := fun j hj => by
    rw [Function.update_of_ne]
    rintro rfl
    exact hi hj
  exact ⟨fun k => k.trans this, fun k => k.trans this.symm⟩

/-- No forecast of the symbol at `i` that depends only on the symbols in `A` beats the conditional
weights given these symbols. -/
theorem gibbs (h0 : ∀ x, 0 ≤ μ x) (A : Finset ℕ) (i : Fin n) (φ : (Fin n → α) → α → ℝ)
    (nn : ∀ x a, 0 ≤ φ x a) (one : ∀ x, ∑ a, φ x a ≤ 1) (loc : ∀ x y, Agree A x y → φ x = φ y)
    (pos : ∀ x, 0 < μ x → 0 < φ x (x i)) :
    ∑ x, μ x * -Real.logb 2 (mass μ (insert (i : ℕ) A) x / mass μ A x) ≤
      ∑ x, μ x * -Real.logb 2 (φ x (x i)) := by
  classical
  set C := insert (i : ℕ) A with hC
  have total : ∑ x, μ x * (φ x (x i) * mass μ A x / mass μ C x) ≤ ∑ x, μ x := by
    calc ∑ x, μ x * (φ x (x i) * mass μ A x / mass μ C x)
        = ∑ x, ∑ y, if Agree A y x then μ y * (φ y (x i) * (μ x / mass μ C x)) else 0 := by
          refine sum_congr rfl fun x _ => ?_
          rw [← sum_filter]
          have e : ∑ y with Agree A y x, μ y * (φ y (x i) * (μ x / mass μ C x)) =
              ∑ y with Agree A y x, μ y * (φ x (x i) * (μ x / mass μ C x)) :=
            sum_congr rfl fun y hy => by rw [loc y x (mem_filter.mp hy).2]
          rw [e, ← sum_mul]
          change _ = mass μ A x * _
          ring
      _ = ∑ y, ∑ x, if Agree A y x then μ y * (φ y (x i) * (μ x / mass μ C x)) else 0 := sum_comm
      _ ≤ ∑ y, μ y := by
          refine sum_le_sum fun y _ => ?_
          rw [← sum_filter, ← mul_sum]
          refine mul_le_of_le_one_right (h0 y) (le_trans ?_ (one y))
          rw [← sum_fiberwise _ (fun x => x i)]
          refine sum_le_sum fun a _ => ?_
          set K := (univ.filter (Agree A y)).filter fun x => x i = a with hK
          have e : ∑ x ∈ K, φ y (x i) * (μ x / mass μ C x) = φ y a * ((∑ x ∈ K, μ x) / ∑ x ∈ K, μ x) := by
            rw [sum_div, mul_sum]
            refine sum_congr rfl fun x hx => ?_
            obtain ⟨hx1, hx2⟩ := mem_filter.mp hx
            have hx1 := (mem_filter.mp hx1).2
            have m : mass μ C x = ∑ z ∈ K, μ z := by
              unfold mass
              congr 1
              ext z
              simp only [hK, hC, mem_filter, mem_univ, true_and, agree_insert, hx2]
              exact and_congr_left fun _ => ⟨fun k => hx1.trans k.symm, fun k => k.symm.trans hx1⟩
            rw [hx2, m]
          rw [e]
          exact mul_le_of_le_one_right (nn y a) (div_self_le_one _)
  have l2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have point (x : Fin n → α) : μ x * -Real.logb 2 (mass μ C x / mass μ A x) - μ x * -Real.logb 2 (φ x (x i)) ≤
      (μ x * (φ x (x i) * mass μ A x / mass μ C x) - μ x) / Real.log 2 := by
    rcases (h0 x).eq_or_lt with e | hx
    · simp [← e]
    have a := mass_pos h0 A hx
    have c := mass_pos h0 C hx
    have f := pos x hx
    have k := Real.log_le_sub_one_of_pos (div_pos (mul_pos f a) c)
    rw [Real.log_div (mul_pos f a).ne' c.ne', Real.log_mul f.ne' a.ne'] at k
    rw [le_div_iff₀ l2, Real.logb, Real.logb, Real.log_div c.ne' a.ne']
    have k' := mul_le_mul_of_nonneg_left k hx.le
    field_simp
    field_simp at k'
    linarith
  have s := sum_le_sum fun x (_ : x ∈ univ) => point x
  rw [sum_sub_distrib, ← sum_div, sum_sub_distrib] at s
  have : (∑ x, μ x * (φ x (x i) * mass μ A x / mass μ C x) - ∑ x, μ x) / Real.log 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr total) l2.le
  linarith

end WeightedReads
