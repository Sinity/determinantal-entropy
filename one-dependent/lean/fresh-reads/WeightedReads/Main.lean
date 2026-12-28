-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import WeightedReads.Attain
import WeightedReads.Value
import Mathlib.Data.ZMod.Defs

/-! # Theorem 1, and the statements printed next to it -/

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace WeightedReads

variable {α : Type*} {n : ℕ} [Fintype α]

section main
variable [MeasurableSpace α] [MeasurableSingletonClass α]

/-- Every admissible set `S` belongs to a one-dependent law whose excess is one whole symbol at the
sites in `S` and `0` at all others. -/
theorem exists_law (hq : 2 ≤ Fintype.card α) (w : Fin n → ℕ) {S : Finset (Fin n)} (hS : Family w S) :
    ∃ p : PMF (Fin n → α), OneDependent p ∧
      ∀ i, excess p i (w i) = if i ∈ S then Real.logb 2 (Fintype.card α) else 0 := by
  have : NeZero (Fintype.card α) := ⟨by omega⟩
  let _ : AddCommGroup α := (Fintype.equivFin α).addCommGroup
  exact ⟨blockLaw α w S, blockLaw_oneDependent hS, fun i => excess_blockLaw hS i⟩

/-- **Theorem 1.** Let `w i` be budgets and `c i` real weights. Over all one-dependent laws on words of
length `n` over an alphabet with `q ≥ 2` symbols, the largest weighted excess `∑ i, c i * R_i(w i)` is
`log₂ q` times the largest total weight of sites whose intervals `[i - w i - 1, i]` are pairwise
disjoint. Both maxima are attained. The paper has `c i ≥ 0`, which is not needed. -/
theorem weighted (hq : 2 ≤ Fintype.card α) (w : Fin n → ℕ) (c : Fin n → ℝ) :
    ∃ m : ℝ, IsGreatest {s | ∃ S, Family w S ∧ ∑ i ∈ S, c i = s} m ∧
      IsGreatest {v | ∃ p : PMF (Fin n → α), OneDependent p ∧ ∑ i, c i * excess p i (w i) = v}
        (Real.logb 2 (Fintype.card α) * m) := by
  classical
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have B0 : 0 ≤ Real.logb 2 (Fintype.card α) :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ Fintype.card α))
  obtain ⟨S, hS, best⟩ := exists_max_image (univ.filter (Family w)) (fun S => ∑ i ∈ S, c i)
    ⟨∅, by simp [Family]⟩
  have hS := (mem_filter.mp hS).2
  have best (T : Finset (Fin n)) (hT : Family w T) : ∑ i ∈ T, c i ≤ ∑ i ∈ S, c i :=
    best T (mem_filter.mpr ⟨mem_univ _, hT⟩)
  refine ⟨∑ i ∈ S, c i, ⟨⟨S, hS, rfl⟩, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨T, hT, rfl⟩
    exact best T hT
  · obtain ⟨p, hp, e⟩ := exists_law hq w hS
    refine ⟨p, hp, ?_⟩
    simp only [e, mul_ite, mul_zero, sum_ite_mem, univ_inter]
    rw [← sum_mul, mul_comm]
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨T, hT, h⟩ := upper hq hp w c
    exact h.trans (mul_le_mul_of_nonneg_left (best T hT) B0)

/-- Theorem 1 with the value `B * D_n` from the recursion. -/
theorem weighted_value (hq : 2 ≤ Fintype.card α) (w : ℕ → ℕ) (c : ℕ → ℝ) (n : ℕ) :
    IsGreatest {v | ∃ p : PMF (Fin n → α), OneDependent p ∧ ∑ i : Fin n, c i * excess p i (w i) = v}
      (Real.logb 2 (Fintype.card α) * value w c n) := by
  obtain ⟨m, hm, h⟩ := weighted (α := α) hq (fun i : Fin n => w i) fun i => c i
  rwa [hm.unique (value_isGreatest w c n)] at h

/-- Unit weights and the same budget `w` at every site: the value is `⌊n / (w + 2)⌋ log₂ q`. -/
theorem equal_budgets (hq : 2 ≤ Fintype.card α) (w n : ℕ) :
    IsGreatest {v | ∃ p : PMF (Fin n → α), OneDependent p ∧ ∑ i, excess p i w = v}
      (Real.logb 2 (Fintype.card α) * (n / (w + 2) : ℕ)) := by
  simpa only [one_mul, value_equal] using weighted_value (α := α) hq (fun _ => w) (fun _ => 1) n

end main

/-- For bits the value is `⌊n / (w + 2)⌋`. -/
theorem equal_budgets_bits (w n : ℕ) :
    IsGreatest {v | ∃ p : PMF (Fin n → Bool), OneDependent p ∧ ∑ i, excess p i w = v}
      ((n / (w + 2) : ℕ) : ℝ) := by
  have h := equal_budgets (α := Bool) (by simp) w n
  have e : Real.logb 2 (Fintype.card Bool : ℝ) = 1 := by
    rw [Fintype.card_bool]
    exact_mod_cast Real.logb_self_eq_one one_lt_two
  rwa [e, one_mul] at h

/-! ### The least loss and the numbers `R_i(w)` -/

/-- **Lemma 4.** If the law is one-dependent, then reading the last `w` earlier symbols, or all if there
are fewer, is optimal. The least loss is the conditional entropy given these symbols. -/
theorem leastLoss_window [MeasurableSpace α] [MeasurableSingletonClass α] {p : PMF (Fin n → α)}
    (h : OneDependent p) (i : Fin n) (w : ℕ) :
    leastLoss p i w = ENNReal.ofReal (condEntropy p {j | (i : ℕ) - w ≤ j ∧ j < i} i) := by
  have : Nonempty α := ⟨p.support_nonempty.some i⟩
  rw [leastLoss_suffix p (cuts_of_oneDependent h),
    condEntropy_eq p (A := Ico ((i : ℕ) - w) i) fun j => by simp]

/-- For every law the least loss with the whole past is the conditional entropy given the past. -/
theorem leastLoss_whole (p : PMF (Fin n → α)) (i : Fin n) {w : ℕ} (hw : (i : ℕ) ≤ w) :
    leastLoss p i w = ENNReal.ofReal (condEntropy p (Set.Iio i) i) := by
  have : Nonempty α := ⟨p.support_nonempty.some i⟩
  rw [leastLoss_past p i hw, pastEntropy_eq]

omit [Fintype α] in
lemma exists_more {i : Fin n} {w : ℕ} (t : Predictor α i w) :
    ∃ s : Predictor α i (w + 1), ∀ x, s.loss x = t.loss x := by
  induction t with
  | guess f => exact ⟨.guess f, fun _ => rfl⟩
  | read j early next ih =>
    choose s hs using ih
    exact ⟨.read j early s, fun x => hs (x j) x⟩
  | toss coin next ih =>
    choose s hs using ih
    exact ⟨.toss coin s, fun x => tsum_congr fun k => by rw [hs k x]⟩

/-- More reads do not hurt: `R_i(w)` is nonincreasing in `w`. -/
theorem excess_antitone (p : PMF (Fin n → α)) (i : Fin n) : Antitone (excess p i) := by
  refine antitone_nat_of_succ_le fun w => sub_le_sub_right ?_ _
  have : Nonempty α := ⟨p.support_nonempty.some i⟩
  refine ENNReal.toReal_mono (leastLoss_ne_top p i w) (le_iInf fun t => ?_)
  obtain ⟨s, hs⟩ := exists_more t
  exact (iInf_le _ s).trans_eq (tsum_congr fun x => by rw [hs x])

/-- With the whole past nothing is lost, that is `R_i(w) = 0` if `w` reaches back to the first site. -/
theorem excess_eq_zero (p : PMF (Fin n → α)) (i : Fin n) {w : ℕ} (hw : (i : ℕ) ≤ w) :
    excess p i w = 0 := by
  have : Nonempty α := ⟨p.support_nonempty.some i⟩
  rw [excess, leastLoss_past p i hw, pastEntropy_eq,
    ENNReal.toReal_ofReal (cond_nonneg (real_nonneg p) _ _), sub_self]

/-- `R_i(w)` is the difference of two least losses, with `w` reads and with the whole past. -/
theorem excess_eq_sub (p : PMF (Fin n → α)) (i : Fin n) (w : ℕ) {v : ℕ} (hv : (i : ℕ) ≤ v) :
    excess p i w = (leastLoss p i w).toReal - (leastLoss p i v).toReal := by
  have h := excess_eq_zero p i hv
  rw [excess] at h ⊢
  linarith

omit [Fintype α] in
/-- A random seed from an arbitrary probability space does not help, if it is independent of the word. -/
theorem leastLoss_le_seed (p : PMF (Fin n → α)) (i : Fin n) (w : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (t : Ω → Predictor α i w) :
    leastLoss p i w ≤ ∫⁻ u, expectedLoss p (t u) ∂μ := by
  calc leastLoss p i w = ∫⁻ _, leastLoss p i w ∂μ := by simp
    _ ≤ _ := lintegral_mono fun u => iInf_le _ (t u)

end WeightedReads
