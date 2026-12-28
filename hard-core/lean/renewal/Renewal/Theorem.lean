import Renewal.Main

/-! # Theorem 1 of the paper, in explicit terms -/

open MeasureTheory ProbabilityTheory

universe u

namespace Renewal

variable {Ω : Type*} [MeasurableSpace Ω]

lemma runProb_one_eq (X : ℤ → Ω → Bool) (μ : Measure Ω) :
    runProb X μ 1 = μ.real {ω | X 0 ω = true ∧ X 2 ω = true} := by
  have : run 0 1 = {0, 2} := by ext x; simp; omega
  simp [runProb, mom, this]

lemma runProb_two_eq (X : ℤ → Ω → Bool) (μ : Measure Ω) :
    runProb X μ 2 = μ.real {ω | X 0 ω = true ∧ X 2 ω = true ∧ X 4 ω = true} := by
  have : run 0 2 = {0, 2, 4} := by ext x; simp; omega
  simp [runProb, mom, this]

lemma runProb_three_eq (X : ℤ → Ω → Bool) (μ : Measure Ω) :
    runProb X μ 3 = μ.real {ω | X 0 ω = true ∧ X 2 ω = true ∧ X 4 ω = true ∧ X 6 ω = true} := by
  have : run 0 3 = {0, 2, 4, 6} := by ext x; simp; omega
  simp [runProb, mom, this]

/-- **Stronger form of Theorem 1.** Instead of renewal it suffices that three points, or four points, at
successive distances two are no more likely than in a renewal with the same density and the same
probability of points at `0` and `2`. The maximum and the maximizing law are unchanged. -/
theorem densest_of_runs :
    ∃ α : ℝ,
      (∀ a : ℝ, (0.45432 < a ∧ a < 0.45434 ∧
        1 - 4 * a + 4 * a ^ 2 + 4 * a ^ 3 - 9 * a ^ 4 = 0) ↔ a = α) ∧
      0.355293425804 ≤ (1 - 2 * α + 3 * α ^ 2) / 2 ∧
      (1 - 2 * α + 3 * α ^ 2) / 2 < 0.355293425805 ∧
      ∃ ν : Measure (ℤ → Bool),
        IsRenewal coord ν ∧ density coord ν = (1 - 2 * α + 3 * α ^ 2) / 2 ∧
        (∀ n : ℕ, palm coord ν {x | spacing coord 0 x = n} ≠ 0 ↔ 2 ≤ n ∧ n ≠ 6 ∧ n ≠ 7) ∧
        ∀ {Ω : Type u} [MeasurableSpace Ω] (X : ℤ → Ω → Bool) (μ : Measure Ω), HardCore X μ →
          μ.real {ω | X 0 ω = true ∧ X 2 ω = true ∧ X 4 ω = true} * density X μ ≤
              μ.real {ω | X 0 ω = true ∧ X 2 ω = true} ^ 2 ∨
            μ.real {ω | X 0 ω = true ∧ X 2 ω = true ∧ X 4 ω = true ∧ X 6 ω = true} *
                density X μ ^ 2 ≤
              μ.real {ω | X 0 ω = true ∧ X 2 ω = true} ^ 3 →
          density X μ ≤ (1 - 2 * α + 3 * α ^ 2) / 2 ∧
          (density X μ = (1 - 2 * α + 3 * α ^ 2) / 2 → μ.map (fun ω i => X i ω) = ν) := by
  obtain ⟨α, r⟩ := exists_root
  obtain ⟨ν, ren, dens, law, best⟩ := r.optimum
  refine ⟨α, fun a => ⟨fun h => ?_, ?_⟩, r.digits.1, r.digits.2, ν, ren, dens, fun n => ?_, ?_⟩
  · refine unique_root r ⟨?_, ?_, h.2.2⟩
    · linarith [h.1]
    · linarith [h.2.1]
  · rintro rfl
    exact ⟨by linarith [r.1], by linarith [r.2.1], r.2.2⟩
  · have e : palm coord ν {x | spacing coord 0 x = n} = ENNReal.ofReal (gap α (P α) n) := by
      rw [← gapLaw_singleton, ← law, Measure.map_apply
        (measurable_spacing ren.measurable 0) (measurableSet_singleton n)]
      rfl
    rw [e, Ne, ENNReal.ofReal_eq_zero, not_le]
    rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n <;> simp [gap]
    · have := support r n hn
      split at this
      · rename_i h
        rw [this]; simp only [lt_irrefl, false_iff]; omega
      · rename_i h
        simp only [this, true_iff]; omega
  · intro Ω _ X μ h s
    refine best X μ h ?_
    rwa [Short, runProb_two_eq, runProb_three_eq, runProb_one_eq, ← density_eq]

/-- The same in terms of the gaps to the right of a point at the origin. It suffices that the first two
gaps, or the first three, all equal to two are no more likely than for independent gaps. -/
theorem densest_of_gaps :
    ∃ α : ℝ,
      (∀ a : ℝ, (0.45432 < a ∧ a < 0.45434 ∧
        1 - 4 * a + 4 * a ^ 2 + 4 * a ^ 3 - 9 * a ^ 4 = 0) ↔ a = α) ∧
      0.355293425804 ≤ (1 - 2 * α + 3 * α ^ 2) / 2 ∧
      (1 - 2 * α + 3 * α ^ 2) / 2 < 0.355293425805 ∧
      ∃ ν : Measure (ℤ → Bool),
        IsRenewal coord ν ∧ density coord ν = (1 - 2 * α + 3 * α ^ 2) / 2 ∧
        (∀ n : ℕ, palm coord ν {x | spacing coord 0 x = n} ≠ 0 ↔ 2 ≤ n ∧ n ≠ 6 ∧ n ≠ 7) ∧
        ∀ {Ω : Type u} [MeasurableSpace Ω] (X : ℤ → Ω → Bool) (μ : Measure Ω), HardCore X μ →
          (palm X μ).real {ω | spacing X 0 ω = 2 ∧ spacing X 1 ω = 2} ≤
              (palm X μ).real {ω | spacing X 0 ω = 2} ^ 2 ∨
            (palm X μ).real {ω | spacing X 0 ω = 2 ∧ spacing X 1 ω = 2 ∧ spacing X 2 ω = 2} ≤
              (palm X μ).real {ω | spacing X 0 ω = 2} ^ 3 →
          density X μ ≤ (1 - 2 * α + 3 * α ^ 2) / 2 ∧
          (density X μ = (1 - 2 * α + 3 * α ^ 2) / 2 → μ.map (fun ω i => X i ω) = ν) := by
  obtain ⟨α, root, lo, hi, ν, ren, dens, supp, best⟩ := densest_of_runs.{u}
  refine ⟨α, root, lo, hi, ν, ren, dens, supp, fun X μ h s => best X μ h ?_⟩
  have g1 := h.runProb_gaps 1
  have g2 := h.runProb_gaps 2
  have g3 := h.runProb_gaps 3
  have e1 : (⋂ j ∈ Finset.range 1, spacing X j ⁻¹' {2}) = {ω | spacing X 0 ω = 2} := by
    ext ω; simp
  have e2 : (⋂ j ∈ Finset.range 2, spacing X j ⁻¹' {2}) =
      {ω | spacing X 0 ω = 2 ∧ spacing X 1 ω = 2} := by
    ext ω; simp [Finset.range_add_one, and_comm]
  have e3 : (⋂ j ∈ Finset.range 3, spacing X j ⁻¹' {2}) =
      {ω | spacing X 0 ω = 2 ∧ spacing X 1 ω = 2 ∧ spacing X 2 ω = 2} := by
    ext ω; simp [Finset.range_add_one]; tauto
  rw [e1] at g1
  rw [e2] at g2
  rw [e3] at g3
  rw [← runProb_two_eq, ← runProb_three_eq, ← runProb_one_eq, density_eq, g1, g2, g3]
  have p0 : 0 ≤ runProb X μ 0 := HardCore.mom_nonneg _
  refine s.imp (fun s => ?_) fun s => ?_
  · linarith [mul_le_mul_of_nonneg_left s (pow_nonneg p0 2)]
  · linarith [mul_le_mul_of_nonneg_left s (pow_nonneg p0 3)]

/-- **Theorem 1.** Among stationary two-dependent hard-core renewals on the integers the greatest
density is `(1 - 2α + 3α²)/2 = 0.355293425804…`, with `α` the only zero of
`1 - 4a + 4a² + 4a³ - 9a⁴` in `(0.45432, 0.45434)`. Exactly one law attains it. Its gaps take exactly
the values `2, 3, 4, …` other than `6` and `7`. -/
theorem densest_renewal :
    ∃ α : ℝ,
      (∀ a : ℝ, (0.45432 < a ∧ a < 0.45434 ∧
        1 - 4 * a + 4 * a ^ 2 + 4 * a ^ 3 - 9 * a ^ 4 = 0) ↔ a = α) ∧
      0.355293425804 ≤ (1 - 2 * α + 3 * α ^ 2) / 2 ∧
      (1 - 2 * α + 3 * α ^ 2) / 2 < 0.355293425805 ∧
      ∃ ν : Measure (ℤ → Bool),
        IsRenewal coord ν ∧ density coord ν = (1 - 2 * α + 3 * α ^ 2) / 2 ∧
        (∀ n : ℕ, palm coord ν {x | spacing coord 0 x = n} ≠ 0 ↔ 2 ≤ n ∧ n ≠ 6 ∧ n ≠ 7) ∧
        ∀ {Ω : Type u} [MeasurableSpace Ω] (X : ℤ → Ω → Bool) (μ : Measure Ω), IsRenewal X μ →
          density X μ ≤ (1 - 2 * α + 3 * α ^ 2) / 2 ∧
          (density X μ = (1 - 2 * α + 3 * α ^ 2) / 2 → μ.map (fun ω i => X i ω) = ν) := by
  obtain ⟨α, root, lo, hi, ν, ren, dens, supp, best⟩ := densest_of_runs.{u}
  refine ⟨α, root, lo, hi, ν, ren, dens, supp, fun X μ h => best X μ h.toHardCore ?_⟩
  rw [← runProb_two_eq, ← runProb_three_eq, ← runProb_one_eq, density_eq]
  exact h.short

/-- The last sentences of Theorem 1 for laws alone: there is exactly one maximizing renewal law. -/
theorem unique_maximizer :
    ∃! ν : Measure (ℤ → Bool), IsRenewal coord ν ∧
      ∀ ν' : Measure (ℤ → Bool), IsRenewal coord ν' → density coord ν' ≤ density coord ν := by
  obtain ⟨α, _, _, _, ν, ren, dens, _, best⟩ := densest_renewal.{0}
  refine ⟨ν, ⟨ren, fun ν' h => dens ▸ (best coord ν' h).1⟩, fun ν' h => ?_⟩
  have e : density coord ν' = density coord ν :=
    le_antisymm (dens ▸ (best coord ν' h.1).1) (h.2 ν ren)
  have := (best coord ν' h.1).2 (e.trans dens)
  rw [← this]
  exact (Measure.map_id (μ := ν')).symm

end Renewal
