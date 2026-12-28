import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Basic.Real.Basic

/-! # Weighted packing of closed integer intervals

Prefix optima give point prices certifying that no fractional packing
beats a maximum weight disjoint subfamily.
-/

open Finset
namespace IntervalPacking

/-- For nonempty intervals [L i, i], the earlier right endpoint must lie
strictly before the later left endpoint. -/
def Separated (L : ℕ → ℕ) (s : Finset ℕ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i < j → i < L j

/-- Packings using eligible endpoints strictly below n. -/
def Prefix (E : Finset ℕ) (L : ℕ → ℕ) (n : ℕ) (s : Finset ℕ) : Prop :=
  s ⊆ E ∧ Separated L s ∧ ∀ i ∈ s, i < n

private theorem optimum (E : Finset ℕ) (L : ℕ → ℕ) (c : ℕ → ℝ) (n : ℕ) :
    ∃ s, Prefix E L n s ∧ ∀ t, Prefix E L n t → ∑ i ∈ t, c i ≤ ∑ i ∈ s, c i := by
  classical
  have he : (E.powerset.filter (Prefix E L n)).Nonempty :=
    ⟨∅, by simp [Prefix, Separated]⟩
  obtain ⟨s, hs, h⟩ := exists_max_image _ (fun t => ∑ i ∈ t, c i) he
  exact ⟨s, (mem_filter.mp hs).2, fun t ht => h t (mem_filter.mpr ⟨mem_powerset.mpr ht.1, ht⟩)⟩

private theorem extend {E : Finset ℕ} {L : ℕ → ℕ} {i : ℕ} {s : Finset ℕ}
    (hi : i ∈ E) (hl : L i ≤ i) (hs : Prefix E L (L i) s) :
    Prefix E L (i+1) (insert i s) := by
  refine ⟨insert_subset hi hs.1, ?_, ?_⟩
  · intro a ha b hb hab
    rcases mem_insert.mp ha with rfl | has
    · rcases mem_insert.mp hb with rfl | hb
      · exact absurd hab (lt_irrefl _)
      · exact absurd hab (not_lt.mpr ((hs.2.2 b hb).le.trans hl))
    · rcases mem_insert.mp hb with rfl | hb
      · exact hs.2.2 a has
      · exact hs.2.1 a has b hb hab
  · intro a ha
    rcases mem_insert.mp ha with rfl | has
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_le ((hs.2.2 a has).le.trans hl)

/-- The capacity bound makes the total fractional charge at most the total price. -/
theorem price_bound (E : Finset ℕ) (L : ℕ → ℕ) (c x p : ℕ → ℝ) (N : ℕ)
    (hend : ∀ i ∈ E, i < N) (hx : ∀ i ∈ E, 0 ≤ x i)
    (cap : ∀ t, ∑ i ∈ E with t ∈ Icc (L i) i, x i ≤ 1)
    (hp : ∀ t, 0 ≤ p t) (pay : ∀ i ∈ E, c i ≤ ∑ t ∈ Icc (L i) i, p t) :
    ∑ i ∈ E, c i * x i ≤ ∑ t ∈ range N, p t := by
  calc
    _ ≤ ∑ i ∈ E, ∑ t ∈ range N, p t * (if t ∈ Icc (L i) i then x i else 0) := by
      refine sum_le_sum fun i hi => ?_
      have he : (range N).filter (fun t => t ∈ Icc (L i) i) = Icc (L i) i := by
        ext t
        exact mem_filter.trans ⟨And.right, fun h =>
          ⟨mem_range.mpr (lt_of_le_of_lt (mem_Icc.mp h).2 (hend i hi)), h⟩⟩
      simp only [mul_ite, mul_zero, ← sum_filter, he, ← sum_mul]
      exact mul_le_mul_of_nonneg_right (pay i hi) (hx i hi)
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun t _ => ?_
      rw [← mul_sum, ← sum_filter]
      exact mul_le_of_le_one_right (hp t) (cap t)

/-- An attained maximum among disjoint subfamilies dominates every feasible
fractional value. Weights may even be signed. -/
theorem packing (E : Finset ℕ) (L : ℕ → ℕ) (c x : ℕ → ℝ)
    (hl : ∀ i ∈ E, L i ≤ i) (hx : ∀ i ∈ E, 0 ≤ x i)
    (cap : ∀ t, ∑ i ∈ E with t ∈ Icc (L i) i, x i ≤ 1) :
    ∃ s ⊆ E, Separated L s ∧
      (∀ u ⊆ E, Separated L u → ∑ i ∈ u, c i ≤ ∑ i ∈ s, c i) ∧
      ∑ i ∈ E, c i * x i ≤ ∑ i ∈ s, c i := by
  let N := E.sup id + 1
  have hend : ∀ i ∈ E, i < N := fun i hi => Nat.lt_succ_of_le (le_sup (f := id) hi)
  choose S hs best using optimum E L c
  let D := fun n => ∑ i ∈ S n, c i
  have zero : 0 ≤ D 0 := by
    simpa using best 0 ∅ (by simp [Prefix, Separated])
  have inc : ∀ t, 0 ≤ D (t+1) - D t := by
    intro t
    exact sub_nonneg.mpr (best (t+1) (S t)
      ⟨(hs t).1, (hs t).2.1, fun i hi => Nat.lt_succ_of_lt ((hs t).2.2 i hi)⟩)
  have pay : ∀ i ∈ E, c i ≤ ∑ t ∈ Icc (L i) i, (D (t+1) - D t) := by
    intro i hi
    have h := best (i+1) _ (extend hi (hl i hi) (hs (L i)))
    have hn : i ∉ S (L i) := fun hmem => not_lt.mpr (hl i hi) ((hs (L i)).2.2 i hmem)
    rw [sum_insert hn] at h
    rw [sum_Icc_sub (hl i hi) D]
    exact le_sub_iff_add_le.mpr h
  refine ⟨S N, (hs N).1, (hs N).2.1, fun u hu sep =>
    best N u ⟨hu, sep, fun i hi => hend i (hu hi)⟩, ?_⟩
  apply (price_bound E L c x _ N hend hx cap inc pay).trans
  rw [sum_range_sub D]
  exact sub_le_self _ zero

/-- Unit load and unit weight on [0,0] attain the bound. -/
theorem singleton_zero : ∃ s ⊆ ({0} : Finset ℕ), Separated id s ∧
    (∑ _i ∈ s, (1 : ℝ)) = 1 := by
  obtain ⟨s, hs, sep, _, bound⟩ :=
    packing {0} id (fun _ => 1) (fun _ => 1) (by simp) (by simp) (by
      intro t
      rw [sum_filter, sum_singleton]
      split
      · exact le_rfl
      · exact zero_le_one)
  refine ⟨s, hs, sep, ?_⟩
  rcases Finset.subset_singleton_iff.mp hs with rfl | rfl
  · simp only [sum_empty, sum_singleton, one_mul] at bound
    exact absurd bound (not_le.mpr zero_lt_one)
  · simp

-- [0,1] and [1,2] meet at 1.
example : ¬ Separated (fun i => i - 1) {1, 2} := by
  intro h
  exact lt_irrefl 1 (h 1 (by simp) 2 (by simp) (by decide))

#check packing
#print axioms packing
#print axioms singleton_zero
end IntervalPacking
