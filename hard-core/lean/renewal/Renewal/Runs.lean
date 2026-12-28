import Renewal.Bound

/-! # Runs in a renewal -/

open MeasureTheory ProbabilityTheory

namespace Renewal

/-- Without adjacent points, `k` gaps of length two are the same as a run of `k + 1` points. -/
lemma gaps_two {y : ℕ → Bool} (h0 : y 0 = true) (hard : ∀ n, ¬ (y n = true ∧ y (n + 1) = true))
    (k : ℕ) : (∀ j < k, gaps y j = 2) ↔ ∀ j ≤ k, y (2 * j) = true := by
  have first : Nat.nth (fun n => y n = true) 0 = 0 := by
    have := Nat.nth_count (p := fun n => y n = true) h0
    rwa [Nat.count_zero] at this
  constructor
  · intro h
    have key : ∀ j ≤ k, Nat.nth (fun n => y n = true) j = 2 * j ∧ y (2 * j) = true := by
      intro j
      induction j with
      | zero => exact fun _ => ⟨first, h0⟩
      | succ j ih =>
        intro hj
        have g := h j (by omega)
        have i := (ih (by omega)).1
        unfold gaps at g
        have e : Nat.nth (fun n => y n = true) (j + 1) = 2 * (j + 1) := by omega
        refine ⟨e, ?_⟩
        have := Nat.nth_mem_of_ne_zero (p := fun n => y n = true) (n := j + 1) (by rw [e]; omega)
        rwa [e] at this
    exact fun j hj => (key j hj).2
  · intro h
    have count : ∀ j ≤ k, Nat.count (fun n => y n = true) (2 * j) = j := by
      intro j
      induction j with
      | zero => exact fun _ => Nat.count_zero _
      | succ j ih =>
        intro hj
        have p := h j (by omega)
        have q : y (2 * j + 1) ≠ true := fun q => hard _ ⟨p, q⟩
        rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, Nat.count_succ, Nat.count_succ, ih (by omega),
          ite_eq_left p, ite_eq_right q]
    have nth : ∀ j ≤ k, Nat.nth (fun n => y n = true) j = 2 * j := fun j hj => by
      have := Nat.nth_count (p := fun n => y n = true) (h j hj)
      rwa [count j hj] at this
    intro j hj
    rw [gaps, nth (j + 1) (by omega), nth j (by omega)]
    omega

variable {Ω : Type*} [MeasurableSpace Ω] {X : ℤ → Ω → Bool} {μ : Measure Ω}

lemma density_eq (X : ℤ → Ω → Bool) (μ : Measure Ω) : density X μ = runProb X μ 0 := by
  rw [density, runProb, run_zero, mom]; simp

/-- A run of `k + 1` points means a point at the origin and `k` gaps equal to two. -/
theorem HardCore.runProb_gaps (h : HardCore X μ) (k : ℕ) :
    runProb X μ k = runProb X μ 0 * (palm X μ).real (⋂ j ∈ Finset.range k, spacing X j ⁻¹' {2}) := by
  have := h.probability
  have m0 : MeasurableSet {ω | X 0 ω = true} := h.measurable 0 (measurableSet_singleton true)
  have ae : {ω | ∀ i ∈ run 0 k, X i ω = true} =ᵐ[μ]
      ({ω | X 0 ω = true} ∩ ⋂ j ∈ Finset.range k, spacing X j ⁻¹' {2} : Set Ω) := by
    have hard : ∀ᵐ ω ∂μ, ∀ i, ¬ (X i ω = true ∧ X (i + 1) ω = true) :=
      ae_all_iff.mpr h.exclusion
    filter_upwards [hard] with ω hω
    change (∀ i ∈ run 0 k, X i ω = true) ↔
      ω ∈ ({ω | X 0 ω = true} ∩ ⋂ j ∈ Finset.range k, spacing X j ⁻¹' {2} : Set Ω)
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage,
      Set.mem_singleton_iff, Finset.mem_range]
    have two (h0 : X 0 ω = true) := gaps_two (y := fun n : ℕ => X n ω) h0
      (fun n => by have := hω n; push_cast; exact this) k
    constructor
    · intro H
      have h0 := H 0 (by simp)
      refine ⟨h0, (two h0).mpr fun j hj => H _ ?_⟩
      simp only [mem_run]; push_cast; omega
    · rintro ⟨h0, H⟩ i hi
      simp only [mem_run] at hi
      have := (two h0).mp H (i / 2).toNat (by omega)
      rwa [show ((2 * (i / 2).toNat : ℕ) : ℤ) = i by omega] at this
  rw [← density_eq, runProb, mom, measureReal_congr ae, density, Measure.real, Measure.real,
    Measure.real, ← cond_mul_eq_inter m0, ENNReal.toReal_mul, mul_comm]
  rfl

/-- In a renewal the gaps equal to two multiply along a run. -/
theorem IsRenewal.runProb_eq (h : IsRenewal X μ) (k : ℕ) :
    runProb X μ k = runProb X μ 0 * (palm X μ).real (spacing X 0 ⁻¹' {2}) ^ k := by
  have prod : palm X μ (⋂ j ∈ Finset.range k, spacing X j ⁻¹' {2}) =
      palm X μ (spacing X 0 ⁻¹' {2}) ^ k := by
    rw [h.independent_gaps.measure_inter_preimage_eq_mul (Finset.range k)
      (sets := fun _ => {2}) fun _ _ => measurableSet_singleton 2]
    simp only [(h.identical_gaps _).measure_mem_eq (measurableSet_singleton 2), Finset.prod_const,
      Finset.card_range]
  rw [h.runProb_gaps, Measure.real, prod, ENNReal.toReal_pow]
  rfl

theorem IsRenewal.short (h : IsRenewal X μ) : Short X μ := by
  refine .inl ?_
  rw [h.runProb_eq 2, h.runProb_eq 1]; exact le_of_eq (by ring)

/-- The upper bound in Theorem 1. -/
theorem IsRenewal.density_le (h : IsRenewal X μ) {α : ℝ} (r : Root α) : density X μ ≤ P α := by
  rw [density_eq]; exact h.toHardCore.bound h.short r

/-- Uniqueness in law of the maximizer in Theorem 1. -/
theorem law_unique {Ω' : Type*} [MeasurableSpace Ω'] {Y : ℤ → Ω' → Bool} {ν : Measure Ω'}
    (hX : HardCore X μ) (hY : HardCore Y ν) (e : ∀ S, mom X μ S = mom Y ν S) :
    μ.map (fun ω i => X i ω) = ν.map (fun ω i => Y i ω) := by
  have := hX.probability
  have := hY.probability
  refine ext_ones fun S => ?_
  rw [Measure.map_apply hX.measurable_family (measurableSet_ones S),
    Measure.map_apply hY.measurable_family (measurableSet_ones S)]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp (e S)

end Renewal
