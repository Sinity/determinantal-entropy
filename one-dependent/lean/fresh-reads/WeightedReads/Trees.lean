-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import WeightedReads.Entropy

/-! Adaptive predictors: what they can reach and what they cannot beat. -/

open Finset
open scoped ENNReal
noncomputable section
namespace WeightedReads

variable {α : Type*} {n : ℕ} [Fintype α]

/-- A set of words that can be recognised from the symbols in `A`. -/
def Local (A : Finset ℕ) (E : Set (Fin n → α)) : Prop := ∀ x y, Agree A x y → x ∈ E → y ∈ E

omit [Fintype α] in
lemma Local.mono {A B : Finset ℕ} {E : Set (Fin n → α)} (h : Local A E) (hab : A ⊆ B) : Local B E :=
  fun x y k => h x y (k.mono hab)

omit [Fintype α] in
lemma Local.read {A : Finset ℕ} {E : Set (Fin n → α)} (h : Local A E) (j : Fin n) (a : α) :
    Local (insert (j : ℕ) A) (E ∩ {x | x j = a}) := fun x y k hx => by
  obtain ⟨k, e⟩ := agree_insert.mp k
  exact ⟨h x y k hx.1, e.symm.trans hx.2⟩

/-- Weights in `[0, ∞]` as real numbers. -/
def real (p : (Fin n → α) → ℝ≥0∞) (x : Fin n → α) : ℝ := (p x).toReal

omit [Fintype α] in
lemma real_nonneg (p : (Fin n → α) → ℝ≥0∞) (x : Fin n → α) : 0 ≤ real p x := ENNReal.toReal_nonneg

/-- The loss at `x` of the best forecast that knows the symbols in `A`. -/
def surprise (p : (Fin n → α) → ℝ≥0∞) (A : Finset ℕ) (i : Fin n) (x : Fin n → α) : ℝ≥0∞ :=
  ENNReal.ofReal (-Real.logb 2 (mass (real p) (insert (i : ℕ) A) x / mass (real p) A x))

omit [Fintype α] in
lemma bits_nonneg (f : PMF α) (a : α) : 0 ≤ -Real.logb 2 (f a).toReal :=
  neg_nonneg.mpr (Real.logb_nonpos one_lt_two ENNReal.toReal_nonneg
    (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using f.coe_le_one a)))

lemma quotient_bits_nonneg {μ : (Fin n → α) → ℝ} (h0 : ∀ x, 0 ≤ μ x) (A : Finset ℕ) (b : ℕ)
    (x : Fin n → α) : 0 ≤ -Real.logb 2 (mass μ (insert b A) x / mass μ A x) :=
  neg_nonneg.mpr (Real.logb_nonpos one_lt_two (div_nonneg (mass_nonneg h0 _ _) (mass_nonneg h0 _ _))
    (div_le_one_of_le₀ (mass_anti h0 (subset_insert _ _) x) (mass_nonneg h0 _ _)))

/-- Expected prices as real numbers. -/
lemma sum_ofReal {p : (Fin n → α) → ℝ≥0∞} (fin : ∀ x, p x ≠ ∞) {h : (Fin n → α) → ℝ}
    (nn : ∀ x, 0 ≤ h x) :
    ∑ x, p x * ENNReal.ofReal (h x) = ENNReal.ofReal (∑ x, real p x * h x) := by
  rw [ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg (real_nonneg p x) (nn x)]
  refine sum_congr rfl fun x _ => ?_
  rw [ENNReal.ofReal_mul (real_nonneg p x), real, ENNReal.ofReal_toReal (fin x)]

lemma sum_surprise {p : (Fin n → α) → ℝ≥0∞} (fin : ∀ x, p x ≠ ∞) (A : Finset ℕ) (i : Fin n) :
    ∑ x, p x * surprise p A i x = ENNReal.ofReal (cond (real p) A i) := by
  unfold surprise
  rw [sum_ofReal fin (quotient_bits_nonneg (real_nonneg p) A i), cond_eq (real_nonneg p)]

/-- A forecast that depends only on the symbols in `A` pays at least the conditional entropy. -/
theorem surprise_le {p : (Fin n → α) → ℝ≥0∞} (fin : ∀ x, p x ≠ ∞) (A : Finset ℕ) (i : Fin n)
    (φ : (Fin n → α) → PMF α) (loc : ∀ x y, Agree A x y → φ x = φ y) :
    ∑ x, p x * surprise p A i x ≤ ∑ x, p x * cost (φ x) (x i) := by
  by_cases pos : ∀ x, p x ≠ 0 → φ x (x i) ≠ 0
  · have e : ∑ x, p x * cost (φ x) (x i) =
        ∑ x, p x * ENNReal.ofReal (-Real.logb 2 (φ x (x i)).toReal) := by
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : p x = 0
      · simp [hx]
      · rw [cost, ite_eq_right (pos x hx)]
    rw [sum_surprise fin, e, sum_ofReal fin fun x => bits_nonneg _ _, cond_eq (real_nonneg p)]
    refine ENNReal.ofReal_le_ofReal (gibbs (real_nonneg p) A i (fun x a => (φ x a).toReal)
      (fun _ _ => ENNReal.toReal_nonneg) (fun x => ?_) (fun x y h => by rw [loc x y h]) fun x hx => ?_)
    · rw [← ENNReal.toReal_sum fun a _ => (φ x).apply_ne_top a, ← tsum_fintype (L := .unconditional _),
        (φ x).tsum_coe, ENNReal.toReal_one]
    · refine ENNReal.toReal_pos (pos x fun h => ?_) ((φ x).apply_ne_top _)
      simp [real, h] at hx
  · push Not at pos
    obtain ⟨x, hx, h⟩ := pos
    refine le_top.trans_eq (Eq.symm (ENNReal.sum_eq_top.mpr ⟨x, mem_univ _, ?_⟩))
    rw [cost, ite_eq_left h, ENNReal.mul_top hx]

omit [Fintype α] in
lemma indicator_fin {p : (Fin n → α) → ℝ≥0∞} (fin : ∀ x, p x ≠ ∞) (E : Set (Fin n → α)) (x : Fin n → α) :
    E.indicator p x ≠ ∞ := by
  classical
  rw [Set.indicator_apply]
  split
  · exact fin x
  · exact ENNReal.zero_ne_top

lemma mass_indicator {p : (Fin n → α) → ℝ≥0∞} {A : Finset ℕ} {E : Set (Fin n → α)} (hE : Local A E)
    {x : Fin n → α} (hx : x ∈ E) : mass (real (E.indicator p)) A x = mass (real p) A x := by
  classical
  refine sum_congr rfl fun y hy => ?_
  rw [real, Set.indicator_of_mem (hE x y (mem_filter.mp hy).2.symm hx), real]

/-- The same bound on a set of words that is recognised from `A`. -/
theorem surprise_le_on {p : (Fin n → α) → ℝ≥0∞} (fin : ∀ x, p x ≠ ∞) {A : Finset ℕ} (i : Fin n)
    {E : Set (Fin n → α)} (hE : Local A E) (φ : (Fin n → α) → PMF α)
    (loc : ∀ x y, Agree A x y → φ x = φ y) :
    ∑ x, E.indicator p x * surprise p A i x ≤ ∑ x, E.indicator p x * cost (φ x) (x i) := by
  refine (sum_congr rfl fun x _ => ?_).trans_le (surprise_le (indicator_fin fin E) A i φ loc)
  by_cases hx : x ∈ E
  · rw [surprise, surprise, mass_indicator hE hx, mass_indicator (hE.mono (subset_insert _ _)) hx]
  · simp [Set.indicator_of_notMem hx]

/-- Reading the symbol at `j` splits a sum over words. -/
lemma sum_read (p : (Fin n → α) → ℝ≥0∞) (E : Set (Fin n → α)) (j : Fin n)
    (h : α → (Fin n → α) → ℝ≥0∞) :
    ∑ a, ∑ x, (E ∩ {x | x j = a}).indicator p x * h a x = ∑ x, E.indicator p x * h (x j) x := by
  classical
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (x j)]
  · congr 1
    simp [Set.indicator_apply]
  · intro a _ ha
    rw [Set.indicator_of_notMem (fun hx : x ∈ E ∩ {x | x j = a} => ha hx.2.symm), zero_mul]
  · exact fun hx => absurd (mem_univ _) hx

omit [Fintype α] in
/-- The predictor's own random choices are averaged. -/
lemma le_toss {ι : Type} (coin : PMF ι) {v : ℝ≥0∞} {h : ι → ℝ≥0∞} (hv : ∀ k, v ≤ h k) :
    v ≤ ∑' k, coin k * h k := by
  calc v = ∑' k, coin k * v := by rw [ENNReal.tsum_mul_right, coin.tsum_coe, one_mul]
    _ ≤ _ := tsum_le_tsum fun k => mul_le_mul_right (hv k) _

lemma sum_toss {ι : Type} (coin : PMF ι) (q : (Fin n → α) → ℝ≥0∞) (h : ι → (Fin n → α) → ℝ≥0∞) :
    ∑ x, q x * ∑' k, coin k * h k x = ∑' k, coin k * ∑ x, q x * h k x := by
  simp_rw [← ENNReal.tsum_mul_left, mul_sum]
  rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  exact sum_congr rfl fun x _ => tsum_congr fun k => mul_left_comm _ _ _

/-- **Lower bound for adaptive predictors.** `V A w E` bounds the loss on the words in `E` of a
predictor that has read the sites in `A` and may still read `w` symbols. -/
theorem tree_lower (p : (Fin n → α) → ℝ≥0∞) (i : Fin n)
    (V : Finset ℕ → ℕ → Set (Fin n → α) → ℝ≥0∞)
    (guess : ∀ A w E, A ⊆ range i → Local A E → ∀ f : PMF α,
      V A w E ≤ ∑ x, E.indicator p x * cost f (x i))
    (read : ∀ A w E, ∀ j : Fin n, A ⊆ range i → Local A E → j < i →
      V A (w + 1) E ≤ ∑ a, V (insert (j : ℕ) A) w (E ∩ {x | x j = a}))
    {w : ℕ} (t : Predictor α i w) : ∀ A E, A ⊆ range i → Local A E →
      V A w E ≤ ∑ x, E.indicator p x * t.loss x := by
  induction t with
  | guess f => exact fun A E hA hE => guess A _ E hA hE f
  | read j hj next ih =>
    intro A E hA hE
    have s := sum_read p E j fun a x => (next a).loss x
    refine (read A _ E j hA hE hj).trans (le_trans (sum_le_sum fun a _ => ?_) s.le)
    exact ih a _ _ (insert_subset (mem_range.mpr hj) hA) (hE.read j a)
  | toss coin next ih =>
    intro A E hA hE
    refine (le_toss coin fun k => ih k A E hA hE).trans_eq ?_
    exact (sum_toss coin _ fun k x => (next k).loss x).symm

omit [Fintype α] in
lemma local_univ : Local (∅ : Finset ℕ) (Set.univ : Set (Fin n → α)) := fun _ _ _ _ => trivial

lemma expectedLoss_eq (p : PMF (Fin n → α)) {i : Fin n} {w : ℕ} (t : Predictor α i w) :
    expectedLoss p t = ∑ x, (Set.univ : Set (Fin n → α)).indicator p x * t.loss x := by
  rw [expectedLoss, tsum_fintype (L := .unconditional _)]
  simp

/-- No predictor beats the forecast that knows the whole past. -/
theorem past_le (p : PMF (Fin n → α)) (i : Fin n) {w : ℕ} (t : Predictor α i w) :
    ENNReal.ofReal (cond (real p) (range i) i) ≤ expectedLoss p t := by
  have h := tree_lower p i (fun _ _ E => ∑ x, E.indicator p x * surprise p (range i) i x)
    (fun A _ E hA hE f => surprise_le_on p.apply_ne_top i (hE.mono hA) (fun _ => f) fun _ _ _ => rfl)
    (fun A _ E j _ _ _ => (sum_read p E j fun _ x => surprise p (range i) i x).ge)
    t ∅ Set.univ (empty_subset _) local_univ
  rw [← expectedLoss_eq] at h
  refine le_trans (le_of_eq ?_) h
  rw [← sum_surprise p.apply_ne_top]
  simp

end WeightedReads
