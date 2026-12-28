-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import WeightedReads.Statement
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Cast.Order.Field

/-! The recursion computes the largest total weight of disjoint intervals. -/

open Finset
noncomputable section
namespace WeightedReads

/-- Admissible sets of sites below `n`, as sets of natural numbers. -/
def Below (w : ℕ → ℕ) (n : ℕ) (S : Finset ℕ) : Prop :=
  (∀ i ∈ S, i < n ∧ w i + 1 ≤ i) ∧ ∀ i ∈ S, ∀ j ∈ S, i < j → i < j - (w j + 1)

lemma value_le_succ (w : ℕ → ℕ) (c : ℕ → ℝ) (i : ℕ) : value w c i ≤ value w c (i + 1) := by
  rw [value]
  split
  · exact le_max_left _ _
  · exact le_rfl

lemma sum_le_value (w : ℕ → ℕ) (c : ℕ → ℝ) (n : ℕ) :
    ∀ S, Below w n S → ∑ i ∈ S, c i ≤ value w c n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hS
    cases n with
    | zero =>
      have : S = ∅ := eq_empty_of_forall_notMem fun i hi => absurd (hS.1 i hi).1 (Nat.not_lt_zero _)
      simp [this, value]
    | succ n =>
      by_cases hn : n ∈ S
      · have hw := (hS.1 n hn).2
        have h := ih (n - (w n + 1)) (by omega) (S.erase n) ⟨fun i hi => ?_, fun i hi j hj =>
          hS.2 i (mem_of_mem_erase hi) j (mem_of_mem_erase hj)⟩
        · rw [← add_sum_erase _ _ hn, value, ite_eq_left hw]
          exact (add_le_add_right h _).trans (le_max_right _ _)
        · obtain ⟨h1, h2⟩ := mem_erase.mp hi
          obtain ⟨h3, h4⟩ := hS.1 i h2
          exact ⟨hS.2 i h2 n hn (by omega), h4⟩
      · refine (ih n (Nat.lt_succ_self n) S ⟨fun i hi => ⟨?_, (hS.1 i hi).2⟩, hS.2⟩).trans
          (value_le_succ w c n)
        have := (hS.1 i hi).1
        have : i ≠ n := by rintro rfl; exact hn hi
        omega

lemma exists_value (w : ℕ → ℕ) (c : ℕ → ℝ) (n : ℕ) :
    ∃ S, Below w n S ∧ ∑ i ∈ S, c i = value w c n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => exact ⟨∅, ⟨by simp, by simp⟩, by simp [value]⟩
    | succ n =>
      obtain ⟨S, hS, e⟩ := ih n (Nat.lt_succ_self n)
      have old : Below w (n + 1) S := ⟨fun i hi => ⟨(hS.1 i hi).1.trans (Nat.lt_succ_self n),
        (hS.1 i hi).2⟩, hS.2⟩
      rw [value]
      split
      next hw =>
        rcases le_total (c n + value w c (n - (w n + 1))) (value w c n) with h | h
        · exact ⟨S, old, by rw [e, max_eq_left h]⟩
        · obtain ⟨T, hT, e'⟩ := ih (n - (w n + 1)) (by omega)
          have lt (i : ℕ) (hi : i ∈ T) : i < n - (w n + 1) := (hT.1 i hi).1
          have hn : n ∉ T := fun h => by have := lt n h; omega
          refine ⟨insert n T, ⟨fun i hi => ?_, fun i hi j hj hij => ?_⟩, ?_⟩
          · rcases mem_insert.mp hi with rfl | hi
            · exact ⟨Nat.lt_succ_self _, hw⟩
            · exact ⟨by have := lt i hi; omega, (hT.1 i hi).2⟩
          · rcases mem_insert.mp hj with ej | hj
            · rcases mem_insert.mp hi with ei | hi
              · omega
              · rw [ej]
                exact lt i hi
            · have := lt j hj
              rcases mem_insert.mp hi with ei | hi
              · omega
              · exact hT.2 i hi j hj hij
          · rw [sum_insert hn, e', max_eq_right h]
      next => exact ⟨S, old, e⟩

/-- The recursion computes the largest total weight of disjoint intervals. -/
theorem value_isGreatest (w : ℕ → ℕ) (c : ℕ → ℝ) (n : ℕ) :
    IsGreatest {s | ∃ S : Finset (Fin n), Family (fun i => w i) S ∧ ∑ i ∈ S, c i = s} (value w c n) := by
  classical
  constructor
  · obtain ⟨S, hS, e⟩ := exists_value w c n
    let T : Finset (Fin n) := univ.filter fun i => (i : ℕ) ∈ S
    have hT (i : Fin n) : i ∈ T ↔ (i : ℕ) ∈ S := by simp [T]
    refine ⟨T, ⟨fun i hi => (hS.1 i ((hT i).mp hi)).2, fun i hi j hj hij => ?_⟩, ?_⟩
    · refine Set.disjoint_left.mpr fun k hk hk' => ?_
      simp only [Set.mem_Icc] at hk hk'
      rcases lt_trichotomy (i : ℕ) j with l | l | l
      · have := hS.2 _ ((hT i).mp hi) _ ((hT j).mp hj) l
        omega
      · exact hij (Fin.ext l)
      · have := hS.2 _ ((hT j).mp hj) _ ((hT i).mp hi) l
        omega
    · have : S = T.map Fin.valEmbedding := by
        ext b
        simp only [mem_map, Fin.valEmbedding_apply]
        refine ⟨fun hb => ⟨⟨b, (hS.1 b hb).1⟩, (hT _).mpr hb, rfl⟩, ?_⟩
        rintro ⟨i, hi, rfl⟩
        exact (hT i).mp hi
      rw [← e, this, sum_map]
      rfl
  · rintro _ ⟨S, hS, rfl⟩
    have := sum_le_value w c n (S.map Fin.valEmbedding) ⟨fun b hb => ?_, fun a ha b hb hab => ?_⟩
    · rwa [sum_map] at this
    · obtain ⟨i, hi, rfl⟩ := mem_map.mp hb
      exact ⟨i.2, hS.1 i hi⟩
    · obtain ⟨i, hi, rfl⟩ := mem_map.mp ha
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hb
      simp only [Fin.valEmbedding_apply] at hab ⊢
      by_contra! h
      have ne : i ≠ j := fun e => by simp [e] at hab
      have sep : Disjoint (Set.Icc ((i : ℕ) - (w i + 1)) i) (Set.Icc ((j : ℕ) - (w j + 1)) j) :=
        hS.2 hi hj ne
      exact Set.disjoint_left.mp sep (Set.mem_Icc.mpr ⟨Nat.sub_le _ _, le_rfl⟩)
        (Set.mem_Icc.mpr ⟨h, hab.le⟩)

lemma value_equal (w n : ℕ) : value (fun _ => w) (fun _ => 1) n = (n / (w + 2) : ℕ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [value]
    | succ n =>
      rw [value, ih n (Nat.lt_succ_self n)]
      split
      next h =>
        rw [ih _ (by omega)]
        have e : (n + 1) / (w + 2) = (n - (w + 1)) / (w + 2) + 1 := by
          rw [← Nat.add_div_right _ (by omega : 0 < w + 2)]
          congr 1
          omega
        have le : n / (w + 2) ≤ (n + 1) / (w + 2) := Nat.div_le_div_right (Nat.le_succ n)
        rw [e] at le ⊢
        rw [max_eq_right (by exact_mod_cast (by omega : n / (w + 2) ≤ 1 + (n - (w + 1)) / (w + 2)))]
        push_cast
        ring
      next h => rw [Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]

/-- The example in the paper: no reads and weights `(0, 3, 5, 3)` give `6`. -/
theorem value_example :
    value (fun _ => 0) (fun i => if i = 1 then 3 else if i = 2 then 5 else if i = 3 then 3 else 0) 4 = 6 := by
  norm_num [value]

end WeightedReads
