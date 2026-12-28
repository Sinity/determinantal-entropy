-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import IntervalPacking
import WeightedReads.Suffix

/-! The excess in terms of entropies, and the upper bound by disjoint intervals. -/

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace WeightedReads

variable {α : Type*} {n : ℕ} [Fintype α]

lemma real_sum (p : PMF (Fin n → α)) : ∑ x, real p x = 1 := by
  unfold real
  rw [← ENNReal.toReal_sum fun x _ => p.apply_ne_top x, ← tsum_fintype (L := .unconditional _),
    p.tsum_coe, ENNReal.toReal_one]

lemma toReal_sum_indicator (p : PMF (Fin n → α)) (A : Finset ℕ) (x : Fin n → α) :
    (∑ y, {y | Agree A y x}.indicator p y).toReal = mass (real p) A x := by
  classical
  rw [ENNReal.toReal_sum fun y _ => indicator_fin p.apply_ne_top _ y, mass, sum_filter]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : Agree A y x <;> simp [h, real]

lemma agree_eq_mass (p : PMF (Fin n → α)) {s : Set (Fin n)} {A : Finset ℕ}
    (h : ∀ j : Fin n, (j : ℕ) ∈ A ↔ j ∈ s) (x : Fin n → α) : agree p s x = mass (real p) A x := by
  rw [← toReal_sum_indicator, agree, PMF.toOuterMeasure_apply_fintype]
  have : {y : Fin n → α | ∀ j ∈ s, y j = x j} = {y | Agree A y x} := by
    ext y
    exact forall_congr' fun j => by rw [h j]
  rw [this]

lemma condEntropy_eq (p : PMF (Fin n → α)) {s : Set (Fin n)} {A : Finset ℕ}
    (h : ∀ j : Fin n, (j : ℕ) ∈ A ↔ j ∈ s) (i : Fin n) : condEntropy p s i = cond (real p) A i := by
  rw [cond_eq (real_nonneg p), condEntropy]
  refine sum_congr rfl fun x _ => ?_
  rw [agree_eq_mass p (A := insert (i : ℕ) A) fun j => by simp [h, Fin.ext_iff], agree_eq_mass p h]
  rfl

lemma pastEntropy_eq (p : PMF (Fin n → α)) (i : Fin n) :
    condEntropy p (Set.Iio i) i = cond (real p) (range i) i :=
  condEntropy_eq p (fun j => by simp) i

lemma cuts_of_oneDependent [MeasurableSpace α] [MeasurableSingletonClass α] {p : PMF (Fin n → α)}
    (h : OneDependent p) : Cuts (real p) := by
  classical
  intro s hs A B hA hB x
  let t : Fin n := ⟨s, hs⟩
  have k := (h t).measure_inter_preimage_eq_mul
    {z | ∀ k : Set.Iio t, (k.1 : ℕ) ∈ A → z k = x k} {z | ∀ k : Set.Ioi t, (k.1 : ℕ) ∈ B → z k = x k}
    (Set.toFinite _).measurableSet (Set.toFinite _).measurableSet
  have eA : (fun (y : Fin n → α) (k : Set.Iio t) => y k) ⁻¹'
      {z | ∀ k : Set.Iio t, (k.1 : ℕ) ∈ A → z k = x k} = {y | Agree A y x} := by
    ext y
    exact ⟨fun h j hj => h ⟨j, hA j hj⟩ hj, fun h k hk => h k.1 hk⟩
  have eB : (fun (y : Fin n → α) (k : Set.Ioi t) => y k) ⁻¹'
      {z | ∀ k : Set.Ioi t, (k.1 : ℕ) ∈ B → z k = x k} = {y | Agree B y x} := by
    ext y
    exact ⟨fun h j hj => h ⟨j, hB j hj⟩ hj, fun h k hk => h k.1 hk⟩
  have eAB : {y | Agree A y x} ∩ {y | Agree B y x} = {y : Fin n → α | Agree (A ∪ B) y x} := by
    ext y
    exact ⟨fun h j hj => (mem_union.mp hj).elim (h.1 j) (h.2 j),
      fun h => ⟨h.mono subset_union_left, h.mono subset_union_right⟩⟩
  rw [eA, eB, eAB, PMF.toMeasure_apply_fintype, PMF.toMeasure_apply_fintype,
    PMF.toMeasure_apply_fintype] at k
  have k := congrArg ENNReal.toReal k
  rwa [ENNReal.toReal_mul, toReal_sum_indicator, toReal_sum_indicator, toReal_sum_indicator] at k

variable [Nonempty α]

lemma excess_nonneg (p : PMF (Fin n → α)) (i : Fin n) (w : ℕ) : 0 ≤ excess p i w := by
  rw [excess, pastEntropy_eq, sub_nonneg]
  exact (ENNReal.ofReal_le_iff_le_toReal (leastLoss_ne_top p i w)).mp (le_iInf fun t => past_le p i t)

/-- For one-dependent words the excess is the entropy lost by seeing only the last `w` symbols. -/
theorem excess_eq_gap [MeasurableSpace α] [MeasurableSingletonClass α] {p : PMF (Fin n → α)}
    (h : OneDependent p) (i : Fin n) (w : ℕ) : excess p i w = gap (real p) w i := by
  rw [excess, pastEntropy_eq, leastLoss_suffix p (cuts_of_oneDependent h),
    ENNReal.toReal_ofReal (cond_nonneg (real_nonneg p) _ _), gap]

/-- **Upper bound.** For every one-dependent law some admissible set of sites pays for the weighted
excess. The weights can have any sign. -/
theorem upper [MeasurableSpace α] [MeasurableSingletonClass α] (hq : 2 ≤ Fintype.card α)
    {p : PMF (Fin n → α)} (h : OneDependent p) (w : Fin n → ℕ) (c : Fin n → ℝ) :
    ∃ S, Family w S ∧ ∑ i, c i * excess p i (w i) ≤ Real.logb 2 (Fintype.card α) * ∑ i ∈ S, c i := by
  classical
  have h0 := real_nonneg p
  have h1 := real_sum p
  have hc := cuts_of_oneDependent h
  set B := Real.logb 2 (Fintype.card α) with hB
  have B0 : 0 < B := Real.logb_pos one_lt_two (by exact_mod_cast hq)
  let v (b : ℕ) : ℕ := if h : b < n then w ⟨b, h⟩ else 0
  let d (b : ℕ) : ℝ := if h : b < n then c ⟨b, h⟩ else 0
  have hv (i : Fin n) : v i = w i := dite_eq_left i.2
  have hd (i : Fin n) : d i = c i := dite_eq_left i.2
  let E := (range n).filter fun b => v b + 1 ≤ b
  let L (b : ℕ) := b - (v b + 1)
  obtain ⟨s, hsE, sep, -, bound⟩ := IntervalPacking.packing E L d (fun b => gap (real p) (v b) b / B)
    (fun b _ => Nat.sub_le _ _) (fun b _ => div_nonneg (gap_nonneg h0 _ _) B0.le) (fun t => by
      rw [← sum_div, div_le_one B0]
      by_cases ht : t < n
      · refine load h0 h1 ⟨t, ht⟩ (hc t ht _ _ (fun j hj => mem_range.mp hj)
          fun j hj => (mem_Ico.mp hj).1) _ v (fun b hb => ?_) fun b hb => ?_
        · exact mem_range.mp (mem_filter.mp (mem_filter.mp hb).1).1
        · have := mem_Icc.mp (mem_filter.mp hb).2
          simp only [L] at this ⊢
          omega
      · rw [sum_eq_zero]
        · exact B0.le
        · intro b hb
          have a := mem_Icc.mp (mem_filter.mp hb).2
          have b' := mem_range.mp (mem_filter.mp (mem_filter.mp hb).1).1
          omega)
  let T : Finset (Fin n) := univ.filter fun i => (i : ℕ) ∈ s
  have hT (i : Fin n) : i ∈ T ↔ (i : ℕ) ∈ s := by simp [T]
  refine ⟨T, ⟨fun i hi => ?_, fun i hi j hj hij => ?_⟩, ?_⟩
  · have := (mem_filter.mp (hsE ((hT i).mp hi))).2
    rwa [hv] at this
  · have hi := (hT i).mp hi
    have hj := (hT j).mp hj
    refine Set.disjoint_left.mpr fun k hk hk' => ?_
    rw [Set.mem_Icc] at hk hk'
    rcases lt_trichotomy (i : ℕ) j with l | l | l
    · have := sep _ hi _ hj l
      simp only [L, hv] at this
      omega
    · exact hij (Fin.ext l)
    · have := sep _ hj _ hi l
      simp only [L, hv] at this
      omega
  · have left : ∑ i, c i * excess p i (w i) = ∑ b ∈ E, d b * gap (real p) (v b) b := by
      calc ∑ i, c i * excess p i (w i) = ∑ i : Fin n, d i * gap (real p) (v i) i :=
            sum_congr rfl fun i _ => by rw [hd, hv, excess_eq_gap h]
        _ = ∑ b ∈ range n, d b * gap (real p) (v b) b :=
            Fin.sum_univ_eq_sum_range (fun b => d b * gap (real p) (v b) b) n
        _ = _ := (sum_subset (filter_subset _ _) fun b hb hb' => by
            rw [gap_eq_zero (by
              have : ¬ v b + 1 ≤ b := fun h => hb' (mem_filter.mpr ⟨hb, h⟩)
              omega), mul_zero]).symm
    have right : ∑ i ∈ T, c i = ∑ b ∈ s, d b := by
      have e : s = T.map Fin.valEmbedding := by
        ext b
        simp only [mem_map, Fin.valEmbedding_apply]
        refine ⟨fun hb => ⟨⟨b, mem_range.mp (mem_filter.mp (hsE hb)).1⟩, (hT _).mpr hb, rfl⟩, ?_⟩
        rintro ⟨i, hi, rfl⟩
        exact (hT i).mp hi
      rw [e, sum_map]
      exact sum_congr rfl fun i _ => (hd i).symm
    rw [left, right]
    have : ∑ b ∈ E, d b * gap (real p) (v b) b = B * ∑ b ∈ E, d b * (gap (real p) (v b) b / B) := by
      rw [mul_sum]
      refine sum_congr rfl fun b _ => ?_
      field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left bound B0.le

end WeightedReads
