-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import WeightedReads.Upper

/-! Independent zero-sum words on disjoint intervals: a one-dependent law that attains the bound. -/

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace WeightedReads

variable {α : Type*} {n : ℕ} [Fintype α] [AddCommGroup α]

/-- The sites in the interval of `i`. -/
def block (w : Fin n → ℕ) (i : Fin n) : Finset (Fin n) :=
  univ.filter fun k => (i : ℕ) - (w i + 1) ≤ k ∧ k ≤ i

omit [Fintype α] [AddCommGroup α] in
lemma mem_block {w : Fin n → ℕ} {i k : Fin n} :
    k ∈ block w i ↔ (i : ℕ) - (w i + 1) ≤ k ∧ (k : ℕ) ≤ i := by
  simp only [block, mem_filter, mem_univ, true_and, Fin.le_def]

omit [Fintype α] [AddCommGroup α] in
lemma self_mem_block (w : Fin n → ℕ) (i : Fin n) : i ∈ block w i :=
  mem_block.mpr ⟨Nat.sub_le _ _, le_rfl⟩

omit [Fintype α] [AddCommGroup α] in
/-- A site lies in at most one interval of an admissible set. -/
lemma Family.unique {w : Fin n → ℕ} {S : Finset (Fin n)} (h : Family w S) {i j k : Fin n} (hi : i ∈ S)
    (hj : j ∈ S) (ki : k ∈ block w i) (kj : k ∈ block w j) : i = j := by
  by_contra hij
  have d := Set.disjoint_left.mp (h.2 hi hj hij)
  exact d (mem_block.mp ki) (mem_block.mp kj)

open Classical in
/-- The words with sum zero on every interval of `S`. -/
def code (α : Type*) [Fintype α] [AddCommGroup α] (w : Fin n → ℕ) (S : Finset (Fin n)) :
    Finset (Fin n → α) :=
  univ.filter fun x => ∀ i ∈ S, ∑ k ∈ block w i, x k = 0

variable {w : Fin n → ℕ} {S : Finset (Fin n)}

lemma mem_code {x : Fin n → α} : x ∈ code α w S ↔ ∀ i ∈ S, ∑ k ∈ block w i, x k = 0 := by
  simp [code]

lemma code_zero : (0 : Fin n → α) ∈ code α w S := mem_code.mpr fun _ _ => by simp

lemma code_add {x y : Fin n → α} (hx : x ∈ code α w S) (hy : y ∈ code α w S) : x + y ∈ code α w S :=
  mem_code.mpr fun i hi => by
    simp only [Pi.add_apply, sum_add_distrib, mem_code.mp hx i hi, mem_code.mp hy i hi, add_zero]

lemma code_neg {x : Fin n → α} (hx : x ∈ code α w S) : -x ∈ code α w S :=
  mem_code.mpr fun i hi => by
    simp only [Pi.neg_apply, sum_neg_distrib, mem_code.mp hx i hi, neg_zero]

lemma code_sub {x y : Fin n → α} (hx : x ∈ code α w S) (hy : y ∈ code α w S) : x - y ∈ code α w S := by
  rw [sub_eq_add_neg]
  exact code_add hx (code_neg hy)

lemma code_add_iff {x v : Fin n → α} (hv : v ∈ code α w S) : x + v ∈ code α w S ↔ x ∈ code α w S :=
  ⟨fun h => by simpa using code_sub h hv, fun h => code_add h hv⟩

lemma code_card_ne_zero : ((code α w S).card : ℝ≥0∞) ≠ 0 :=
  Nat.cast_ne_zero.mpr (card_pos.mpr ⟨0, code_zero⟩).ne'

variable (α w S) in
open Classical in
/-- The uniform law on the words with sum zero on every interval of `S`. -/
def blockLaw : PMF (Fin n → α) :=
  PMF.ofFintype (fun x => if x ∈ code α w S then ((code α w S).card : ℝ≥0∞)⁻¹ else 0) (by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul,
      ENNReal.mul_inv_cancel code_card_ne_zero (ENNReal.natCast_ne_top _)])

open Classical in
lemma blockLaw_apply (x : Fin n → α) :
    blockLaw α w S x = if x ∈ code α w S then ((code α w S).card : ℝ≥0∞)⁻¹ else 0 := rfl

lemma blockLaw_add {v : Fin n → α} (hv : v ∈ code α w S) (x : Fin n → α) :
    blockLaw α w S (x + v) = blockLaw α w S x := by
  classical
  simp only [blockLaw_apply, code_add_iff hv]

/-! ### One-dependence -/

open Classical in
/-- The sites after `t` in the interval that contains `t`. -/
def rest (w : Fin n → ℕ) (S : Finset (Fin n)) (t : Fin n) : Finset (Fin n) :=
  univ.filter fun k => t < k ∧ ∃ i ∈ S, t ∈ block w i ∧ k ∈ block w i

/-- Keep the symbols before `t`, delete those after `t`, and repair the sum at `t`. -/
def cutAt (w : Fin n → ℕ) (S : Finset (Fin n)) (t : Fin n) : (Fin n → α) →+ (Fin n → α) where
  toFun d k := (if k ≤ t then d k else 0) + if k = t then ∑ j ∈ rest w S t, d j else 0
  map_zero' := by funext k; simp
  map_add' x y := by
    funext k
    by_cases h : k ≤ t <;> by_cases h' : k = t <;> simp [h, h', sum_add_distrib] <;> abel

omit [Fintype α] in
lemma cutAt_apply (t : Fin n) (d : Fin n → α) (k : Fin n) : cutAt w S t d k =
    (if k ≤ t then d k else 0) + if k = t then ∑ j ∈ rest w S t, d j else 0 := rfl

omit [Fintype α] in
lemma cutAt_lt {t k : Fin n} (h : k < t) (d : Fin n → α) : cutAt w S t d k = d k := by
  rw [cutAt_apply, ite_eq_left h.le, ite_eq_right h.ne, add_zero]

omit [Fintype α] in
lemma cutAt_gt {t k : Fin n} (h : t < k) (d : Fin n → α) : cutAt w S t d k = 0 := by
  rw [cutAt_apply, ite_eq_right (not_le.mpr h), ite_eq_right h.ne', add_zero]

omit [Fintype α] in
lemma cutAt_cutAt (t : Fin n) (d : Fin n → α) : cutAt w S t (cutAt w S t d) = cutAt w S t d := by
  classical
  funext k
  rcases lt_trichotomy k t with h | rfl | h
  · rw [cutAt_lt h]
  · rw [cutAt_apply (d := cutAt w S k d), ite_eq_left le_rfl, ite_eq_left rfl, sum_eq_zero, add_zero]
    intro j hj
    exact cutAt_gt (mem_filter.mp hj).2.1 d
  · rw [cutAt_gt h, cutAt_gt h]

lemma cutAt_mem (hS : Family w S) (t : Fin n) {d : Fin n → α} (hd : d ∈ code α w S) :
    cutAt w S t d ∈ code α w S := by
  classical
  refine mem_code.mpr fun i hi => ?_
  have zero := mem_code.mp hd i hi
  simp only [cutAt_apply, sum_add_distrib]
  by_cases ht : t ∈ block w i
  · have r : rest w S t = (block w i).filter fun k => ¬ k ≤ t := by
      ext k
      simp only [rest, mem_filter, mem_univ, true_and, not_le]
      constructor
      · rintro ⟨h, j, hj, tj, kj⟩
        rw [hS.unique hi hj ht tj]
        exact ⟨kj, h⟩
      · exact fun h => ⟨h.2, i, hi, ht, h.1⟩
    rw [sum_ite_eq' (block w i) t, ite_eq_left ht, ← sum_filter, r, sum_filter_add_sum_filter_not, zero]
  · rw [sum_ite_eq' (block w i) t, ite_eq_right ht, add_zero]
    rw [mem_block, not_and_or, not_le, not_le] at ht
    rcases ht with ht | ht
    · refine sum_eq_zero fun k hk => ite_eq_right fun h => ?_
      have := (mem_block.mp hk).1
      have h : (k : ℕ) ≤ t := h
      omega
    · rw [← zero]
      refine sum_congr rfl fun k hk => ite_eq_left ?_
      have := (mem_block.mp hk).2
      exact Fin.le_def.mpr (by omega)

/-- Exchange the symbols after `t` of two words, and repair the sums at `t`. -/
def exchange (w : Fin n → ℕ) (S : Finset (Fin n)) (t : Fin n) (x : (Fin n → α) × (Fin n → α)) :
    (Fin n → α) × (Fin n → α) :=
  (x.2 + cutAt w S t (x.1 - x.2), x.1 + cutAt w S t (x.2 - x.1))

omit [Fintype α] in
lemma exchange_exchange (t : Fin n) (x : (Fin n → α) × (Fin n → α)) :
    exchange w S t (exchange w S t x) = x := by
  obtain ⟨x, y⟩ := x
  unfold exchange
  ext1 <;> simp only [map_sub, map_add, cutAt_cutAt] <;> abel

omit [Fintype α] in
lemma exchange_left {t k : Fin n} (h : k < t) (x : (Fin n → α) × (Fin n → α)) :
    (exchange w S t x).1 k = x.1 k ∧ (exchange w S t x).2 k = x.2 k := by
  simp [exchange, cutAt_lt h]

omit [Fintype α] in
lemma exchange_right {t k : Fin n} (h : t < k) (x : (Fin n → α) × (Fin n → α)) :
    (exchange w S t x).1 k = x.2 k ∧ (exchange w S t x).2 k = x.1 k := by
  simp [exchange, cutAt_gt h]

theorem blockLaw_oneDependent [MeasurableSpace α] [MeasurableSingletonClass α] (hS : Family w S) :
    OneDependent (blockLaw α w S) := by
  classical
  intro t
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s r _ _
  set f : (Fin n → α) → Set.Iio t → α := fun x k => x k
  set g : (Fin n → α) → Set.Ioi t → α := fun x k => x k
  set G := code α w S with hG
  let cnt (E : Set (Fin n → α)) : ℕ := (G.filter (· ∈ E)).card
  have meas (E : Set (Fin n → α)) :
      (blockLaw α w S).toMeasure E = (cnt E : ℝ≥0∞) / G.card := by
    calc (blockLaw α w S).toMeasure E = ∑ x, E.indicator (blockLaw α w S) x :=
          PMF.toMeasure_apply_fintype _ _
      _ = ∑ x ∈ G, E.indicator (blockLaw α w S) x :=
          (sum_subset (subset_univ G) fun x _ hx => by
            simp [Set.indicator_apply, blockLaw_apply, ← hG, hx]).symm
      _ = ∑ x ∈ G, if x ∈ E then (G.card : ℝ≥0∞)⁻¹ else 0 := sum_congr rfl fun x hx => by
            simp [Set.indicator_apply, blockLaw_apply, ← hG, hx]
      _ = _ := by rw [← sum_filter, sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have key : cnt (f ⁻¹' s ∩ g ⁻¹' r) * G.card = cnt (f ⁻¹' s) * cnt (g ⁻¹' r) := by
    simp only [cnt]
    rw [← card_product, ← card_product]
    have mem {x y : Fin n → α} (hx : x ∈ G) (hy : y ∈ G) :
        (exchange w S t (x, y)).1 ∈ G ∧ (exchange w S t (x, y)).2 ∈ G :=
      ⟨code_add hy (cutAt_mem hS t (code_sub hx hy)), code_add hx (cutAt_mem hS t (code_sub hy hx))⟩
    have left (x : (Fin n → α) × (Fin n → α)) :
        f (exchange w S t x).1 = f x.1 ∧ f (exchange w S t x).2 = f x.2 :=
      ⟨funext fun k => (exchange_left k.2 x).1, funext fun k => (exchange_left k.2 x).2⟩
    have right (x : (Fin n → α) × (Fin n → α)) :
        g (exchange w S t x).1 = g x.2 ∧ g (exchange w S t x).2 = g x.1 :=
      ⟨funext fun k => (exchange_right k.2 x).1, funext fun k => (exchange_right k.2 x).2⟩
    refine card_nbij' (exchange w S t) (exchange w S t) ?_ ?_ (fun x _ => exchange_exchange t x)
      fun x _ => exchange_exchange t x
    · rintro ⟨x, y⟩ h
      simp only [mem_coe, mem_product, mem_filter, Set.mem_inter_iff, Set.mem_preimage] at h ⊢
      obtain ⟨⟨hx, hs, hr⟩, hy⟩ := h
      exact ⟨⟨(mem hx hy).1, by rw [(left _).1]; exact hs⟩, (mem hx hy).2, by rw [(right _).2]; exact hr⟩
    · rintro ⟨x, y⟩ h
      simp only [mem_coe, mem_product, mem_filter, Set.mem_inter_iff, Set.mem_preimage] at h ⊢
      obtain ⟨⟨hx, hs⟩, hy, hr⟩ := h
      exact ⟨⟨(mem hx hy).1, by rw [(left _).1]; exact hs, by rw [(right _).1]; exact hr⟩, (mem hx hy).2⟩
  have N0 : (G.card : ℝ≥0∞) ≠ 0 := code_card_ne_zero
  have N1 : (G.card : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  rw [meas, meas, meas, ← ENNReal.mul_div_mul_right _ _ N0 N1, ← Nat.cast_mul, key, Nat.cast_mul,
    ENNReal.mul_div_mul_comm (.inl N0) (.inl N1)]

end WeightedReads
