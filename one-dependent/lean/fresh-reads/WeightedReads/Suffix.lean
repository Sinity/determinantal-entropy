-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import WeightedReads.Best

/-! For one-dependent words the last `w` symbols are the best reads. -/

open Finset
open scoped ENNReal
noncomputable section
namespace WeightedReads

variable {α : Type*} {n : ℕ} [Fintype α] [Nonempty α]

omit [Nonempty α] in
/-- Independence of all groups of symbols on the two sides of a site. -/
def Cuts (μ : (Fin n → α) → ℝ) : Prop :=
  ∀ s : ℕ, s < n → ∀ A B : Finset ℕ, (∀ j ∈ A, j < s) → (∀ j ∈ B, s < j) → Split μ A B

omit [Nonempty α] in
/-- A read beyond an unread site is worthless. -/
lemma surprise_far {p : (Fin n → α) → ℝ≥0∞} (fin : ∀ x, p x ≠ ∞) (hc : Cuts (real p)) {D : Finset ℕ}
    {i : Fin n} {j s : ℕ} (hj : j < s) (hs : s < i) (hD : s ∉ D) (x : Fin n → α) :
    p x * surprise p (insert j D) i x = p x * surprise p D i x := by
  by_cases hx : p x = 0
  · simp [hx]
  have hx' : 0 < real p x := ENNReal.toReal_pos hx (fin x)
  have pos (A : Finset ℕ) := (mass_pos (real_nonneg p) A hx').ne'
  let L := D.filter (· < s)
  let U := D.filter (s < ·)
  have split : D = L ∪ U := by
    ext k
    simp only [L, U, mem_union, mem_filter]
    refine ⟨fun h => ?_, fun h => h.elim And.left And.left⟩
    rcases lt_trichotomy k s with h' | rfl | h'
    · exact .inl ⟨h, h'⟩
    · exact absurd h hD
    · exact .inr ⟨h, h'⟩
  have hL : ∀ k ∈ L, k < s := fun k hk => (mem_filter.mp hk).2
  have hU : ∀ k ∈ U, s < k := fun k hk => (mem_filter.mp hk).2
  have hL' : ∀ k ∈ insert j L, k < s := fun k hk =>
    (mem_insert.mp hk).elim (fun e => e ▸ hj) (hL k)
  have hU' : ∀ k ∈ insert (i : ℕ) U, s < k := fun k hk =>
    (mem_insert.mp hk).elim (fun e => e ▸ hs) (hU k)
  have hn := hs.trans i.2
  have e₁ : mass (real p) (insert (i : ℕ) (insert j D)) x =
      mass (real p) (insert j L) x * mass (real p) (insert (i : ℕ) U) x := by
    rw [← hc s hn _ _ hL' hU' x, split, insert_union, union_insert, insert_comm]
  have e₂ : mass (real p) (insert j D) x = mass (real p) (insert j L) x * mass (real p) U x := by
    rw [← hc s hn _ _ hL' hU x, split, insert_union]
  have e₃ : mass (real p) (insert (i : ℕ) D) x = mass (real p) L x * mass (real p) (insert (i : ℕ) U) x := by
    rw [← hc s hn _ _ hL hU' x, split, union_insert]
  have e₄ : mass (real p) D x = mass (real p) L x * mass (real p) U x := by
    rw [← hc s hn _ _ hL hU x, split]
  rw [surprise, surprise, e₁, e₂, e₃, e₄, mul_div_mul_left _ _ (pos _), mul_div_mul_left _ _ (pos _)]

/-- Knowing more symbols does not hurt, on every set of words recognised from the first ones. -/
lemma surprise_anti {p : (Fin n → α) → ℝ≥0∞} (fin : ∀ x, p x ≠ ∞) {A D D' : Finset ℕ} {i : Fin n}
    {E : Set (Fin n → α)} (hE : Local A E) (hA : A ⊆ D) (hD : D ⊆ D') (hi : (i : ℕ) ∉ D') :
    ∑ x, E.indicator p x * surprise p D' i x ≤ ∑ x, E.indicator p x * surprise p D i x := by
  refine (surprise_le_on fin i (hE.mono (hA.trans hD)) (given p D i)
    fun x y h => given_loc (fun h' => hi (hD h')) (h.mono hD)).trans_eq ?_
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ E
  · rw [Set.indicator_of_mem hx, mul_cost_given fin fun h' => hi (hD h')]
  · simp [Set.indicator_of_notMem hx]

/-- The first site of the shortest final part before `i` with at most `w` sites outside `A` in every
longer choice. -/
def start (i : ℕ) (A : Finset ℕ) (w : ℕ) : ℕ :=
  Nat.find (p := fun m => m ≤ i ∧ (Ico m i \ A).card ≤ w) ⟨i, le_rfl, by simp⟩

lemma start_spec (i : ℕ) (A : Finset ℕ) (w : ℕ) :
    start i A w ≤ i ∧ (Ico (start i A w) i \ A).card ≤ w :=
  Nat.find_spec (p := fun m => m ≤ i ∧ (Ico m i \ A).card ≤ w) ⟨i, le_rfl, by simp⟩

lemma start_le {i : ℕ} {A : Finset ℕ} {w m : ℕ} (hm : m ≤ i) (h : (Ico m i \ A).card ≤ w) :
    start i A w ≤ m := Nat.find_min' _ ⟨hm, h⟩

lemma start_empty (i w : ℕ) : start i ∅ w = i - w := by
  refine le_antisymm (start_le (Nat.sub_le _ _) (by simp; omega)) ?_
  have := (start_spec i ∅ w).2
  simp only [sdiff_empty, Nat.card_Ico] at this
  omega

/-- **Lemma 4.** If the word is one-dependent, no predictor with `w` reads beats the last `w`
symbols. -/
theorem suffix_le (p : PMF (Fin n → α)) (hc : Cuts (real p)) (i : Fin n) {w : ℕ} (t : Predictor α i w) :
    ENNReal.ofReal (cond (real p) (Ico (i - w) i) i) ≤ expectedLoss p t := by
  have fin := p.apply_ne_top
  let C (A : Finset ℕ) (w : ℕ) := A ∪ Ico (start i A w) i
  have hi (A : Finset ℕ) (hA : A ⊆ range i) (m : ℕ) : (i : ℕ) ∉ A ∪ Ico m i := by
    simp only [mem_union, mem_Ico, lt_irrefl, and_false, or_false]
    exact fun h => lt_irrefl _ (mem_range.mp (hA h))
  have h := tree_lower p i (fun A w E => ∑ x, E.indicator p x * surprise p (C A w) i x) ?_ ?_
    t ∅ Set.univ (empty_subset _) local_univ
  · rw [← expectedLoss_eq] at h
    refine le_trans (le_of_eq ?_) h
    rw [← sum_surprise fin]
    simp [C, start_empty]
  · intro A w E hA hE f
    refine surprise_le_on fin i (hE.mono subset_union_left) (fun _ => f) fun _ _ _ => rfl
  · intro A w E j hA hE hj
    have hj : (j : ℕ) < i := hj
    set m := start i (insert (j : ℕ) A) w with hm
    obtain ⟨m1, m2⟩ := start_spec i (insert (j : ℕ) A) w
    rw [← hm] at m1 m2
    rw [sum_read p E j fun _ x => surprise p (C (insert (j : ℕ) A) w) i x]
    change _ ≤ ∑ x, E.indicator p x * surprise p (insert (j : ℕ) A ∪ Ico m i) i x
    rcases le_or_gt m j with hmj | hmj
    · have b : (Ico m i \ A).card ≤ w + 1 := by
        refine le_trans (card_le_card (t := insert (j : ℕ) (Ico m i \ insert (j : ℕ) A)) fun k hk => ?_)
          ((card_insert_le _ _).trans (Nat.succ_le_succ m2))
        simp only [mem_insert, mem_sdiff] at hk ⊢
        tauto
      have s := start_le m1 b
      refine surprise_anti fin hE ((subset_insert _ _).trans subset_union_left) ?_ (hi A hA _)
      refine union_subset (insert_subset ?_ subset_union_left) ((Ico_subset_Ico_left s).trans subset_union_right)
      exact mem_union_right _ (mem_Ico.mpr ⟨s.trans hmj, hj⟩)
    · obtain ⟨s, hs⟩ : ∃ s, m = s + 1 := ⟨m - 1, by omega⟩
      have hsm : ¬ (s ≤ i ∧ (Ico s i \ insert (j : ℕ) A).card ≤ w) :=
        fun h => absurd (start_le h.1 h.2) (by omega)
      have hsi : s < i := by omega
      have ins : Ico s (i : ℕ) = insert s (Ico m i) := by
        ext k
        simp only [mem_insert, mem_Ico]
        omega
      have hsA : s ∉ insert (j : ℕ) A := fun h => hsm ⟨hsi.le, by
        rw [ins, insert_sdiff_of_mem _ h]; exact m2⟩
      have hjs : (j : ℕ) < s := lt_of_le_of_ne (by omega) fun e => hsA (e ▸ mem_insert_self _ _)
      have b : (Ico s i \ A).card ≤ w + 1 := by
        refine le_trans (card_le_card (t := insert s (Ico m i \ insert (j : ℕ) A)) fun k hk => ?_)
          ((card_insert_le _ _).trans (Nat.succ_le_succ m2))
        rw [ins] at hk
        simp only [mem_insert, mem_sdiff, mem_Ico] at hk ⊢
        rcases hk with ⟨rfl | hk, hk'⟩
        · exact .inl rfl
        · exact .inr ⟨hk, fun h => h.elim (by omega) hk'⟩
      have l := start_le hsi.le b
      have hsD : s ∉ A ∪ Ico m i := by
        simp only [mem_union, mem_Ico, not_or]
        exact ⟨fun h => hsA (mem_insert_of_mem h), by omega⟩
      rw [insert_union]
      refine (surprise_anti (D := A ∪ Ico m i) fin hE subset_union_left
        (union_subset_union_right (Ico_subset_Ico_left (by omega))) (hi A hA _)).trans_eq ?_
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ E
      · rw [Set.indicator_of_mem hx, surprise_far fin hc hjs hsi hsD]
      · simp [Set.indicator_of_notMem hx]

/-- The least expected loss for one-dependent words. -/
theorem leastLoss_suffix (p : PMF (Fin n → α)) (hc : Cuts (real p)) (i : Fin n) (w : ℕ) :
    leastLoss p i w = ENNReal.ofReal (cond (real p) (Ico (i - w) i) i) := by
  refine le_antisymm (leastLoss_le p i (fun j hj => mem_range.mpr (mem_Ico.mp hj).2) ?_)
    (le_iInf fun t => suffix_le p hc i t)
  simp
  omega

end WeightedReads
